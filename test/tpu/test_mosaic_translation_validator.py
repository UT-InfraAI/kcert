"""Tests for Google TPU Mosaic MLIR DMA Manifest Translation Validator (kcert.tpu-dma-manifest/v1).

Covers:
- Positive Mosaic MLIR kernels (`tpu_v5e` 128x128, `tpu_v6e` 256x256, tiled K-loop GEMM)
  including execution in the physical TPU TensorCore simulator (`mosaic_sim.py`).
- >= 9 tampered-MLIR negative controls verifying fail-closed rejection on any mismatch.
"""
from __future__ import annotations

import copy
import json
from pathlib import Path
import sys
import tempfile
from typing import Any
import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
TPU_TEST_DIR = Path(__file__).resolve().parent
if str(TPU_TEST_DIR) not in sys.path:
    sys.path.insert(0, str(TPU_TEST_DIR))

from runtime.backend.mosaic_tpu import (
    MosaicValidationError,
    compile_mosaic_mlir,
    validate_mosaic_mlir,
    verify_mosaic_dma_manifest,
)
from mosaic_sim import execute_mosaic_mlir, round_to_bf16_fp32


# ---------------------------------------------------------------------------
# Reference Atomic-Printer-format Mosaic MLIR Kernels + Manifests
# ---------------------------------------------------------------------------


def _gemm_tile_kernel(tpu_arch: str = "tpu_v5e") -> tuple[str, dict[str, Any]]:
    tile = 128 if tpu_arch == "tpu_v5e" else 256
    vmem_limit = 16777216 if tpu_arch == "tpu_v5e" else 33554432
    ab_bytes = tile * tile * 2
    c_bytes = tile * tile * 4

    mlir = f"""module {{
  func.func @tpu_gemm_tile(%A: memref<{tile}x{tile}xbf16>, %B: memref<{tile}x{tile}xbf16>, %C: memref<{tile}x{tile}xf32>) {{
    %a_tile = tpu.vmem_alloc {{byte_offset = 0, byte_len = {ab_bytes}}} : memref<{tile}x{tile}xbf16, #tpu.vmem>
    tpu.vmem_zero %a_tile
    %b_tile = tpu.vmem_alloc {{byte_offset = {ab_bytes}, byte_len = {ab_bytes}}} : memref<{tile}x{tile}xbf16, #tpu.vmem>
    tpu.vmem_zero %b_tile
    %c_tile = tpu.vmem_alloc {{byte_offset = {2 * ab_bytes}, byte_len = {c_bytes}}} : memref<{tile}x{tile}xf32, #tpu.vmem>
    tpu.vmem_zero %c_tile
    tpu.enqueue_dma %A[0, 0], %a_tile[0, 0] {{rows = {tile}, cols = {tile}, sem = 0}}
    tpu.enqueue_dma %B[0, 0], %b_tile[0, 0] {{rows = {tile}, cols = {tile}, sem = 1}}
    tpu.wait_dma {{sem = 0}}
    tpu.wait_dma {{sem = 1}}
    tpu.matmul %a_tile, %b_tile, %c_tile {{m = {tile}, n = {tile}, k = {tile}, accumulate = true}}
    tpu.enqueue_dma %c_tile[0, 0], %C[0, 0] {{rows = {tile}, cols = {tile}, sem = 2}}
    tpu.wait_dma {{sem = 2}}
    return
  }}
}}
"""
    manifest = {
        "schema": "kcert.tpu-dma-manifest/v1",
        "kernel_name": "tpu_gemm_tile",
        "tpu_arch": tpu_arch,
        "mxu_dim": tile,
        "vmem_bytes_limit": vmem_limit,
        "vmem_allocs": [
            {"buf_id": 0, "name": "%a_tile", "byte_offset": 0, "byte_len": ab_bytes, "shape": [tile, tile], "dtype": "bf16"},
            {"buf_id": 1, "name": "%b_tile", "byte_offset": ab_bytes, "byte_len": ab_bytes, "shape": [tile, tile], "dtype": "bf16"},
            {"buf_id": 2, "name": "%c_tile", "byte_offset": 2 * ab_bytes, "byte_len": c_bytes, "shape": [tile, tile], "dtype": "f32"},
        ],
        "ops": [
            {"kind": "vmem_zero", "buf": "%a_tile"},
            {"kind": "vmem_zero", "buf": "%b_tile"},
            {"kind": "vmem_zero", "buf": "%c_tile"},
            {"kind": "enqueue_dma", "sem": 0, "src": "%A", "dst": "%a_tile", "rows": tile, "cols": tile},
            {"kind": "enqueue_dma", "sem": 1, "src": "%B", "dst": "%b_tile", "rows": tile, "cols": tile},
            {"kind": "wait_dma", "sem": 0},
            {"kind": "wait_dma", "sem": 1},
            {"kind": "matmul", "lhs": "%a_tile", "rhs": "%b_tile", "acc": "%c_tile", "m": tile, "n": tile, "k": tile, "accumulate": True},
            {"kind": "enqueue_dma", "sem": 2, "src": "%c_tile", "dst": "%C", "rows": tile, "cols": tile},
            {"kind": "wait_dma", "sem": 2},
        ],
    }
    return mlir, manifest


def _kloop_v5e_gemm_kernel() -> tuple[str, dict[str, Any]]:
    mlir = """module {
  func.func @tpu_kloop_gemm(%A: memref<128x256xbf16>, %B: memref<256x128xbf16>, %C: memref<128x128xf32>) {
    %a_tile = tpu.vmem_alloc {byte_offset = 0, byte_len = 32768} : memref<128x128xbf16, #tpu.vmem>
    %b_tile = tpu.vmem_alloc {byte_offset = 32768, byte_len = 32768} : memref<128x128xbf16, #tpu.vmem>
    %c_tile = tpu.vmem_alloc {byte_offset = 65536, byte_len = 65536} : memref<128x128xf32, #tpu.vmem>
    tpu.vmem_zero %c_tile
    scf.for %ki = 0 to 256 step 128 {
      tpu.vmem_zero %a_tile
      tpu.vmem_zero %b_tile
      tpu.enqueue_dma %A[0, %ki], %a_tile[0, 0] {rows = 128, cols = 128, sem = 0}
      tpu.enqueue_dma %B[%ki, 0], %b_tile[0, 0] {rows = 128, cols = 128, sem = 1}
      tpu.wait_dma {sem = 0}
      tpu.wait_dma {sem = 1}
      tpu.matmul %a_tile, %b_tile, %c_tile {m = 128, n = 128, k = 128, accumulate = (%ki > 0)}
    }
    tpu.enqueue_dma %c_tile[0, 0], %C[0, 0] {rows = 128, cols = 128, sem = 2}
    tpu.wait_dma {sem = 2}
    return
  }
}
"""
    manifest = {
        "schema": "kcert.tpu-dma-manifest/v1",
        "kernel_name": "tpu_kloop_gemm",
        "tpu_arch": "tpu_v5e",
        "mxu_dim": 128,
        "vmem_bytes_limit": 16777216,
        "vmem_allocs": [
            {"buf_id": 0, "name": "%a_tile", "byte_offset": 0, "byte_len": 32768, "shape": [128, 128], "dtype": "bf16"},
            {"buf_id": 1, "name": "%b_tile", "byte_offset": 32768, "byte_len": 32768, "shape": [128, 128], "dtype": "bf16"},
            {"buf_id": 2, "name": "%c_tile", "byte_offset": 65536, "byte_len": 65536, "shape": [128, 128], "dtype": "f32"},
        ],
        "ops": [
            {"kind": "vmem_zero", "buf": "%c_tile"},
            {"kind": "vmem_zero", "buf": "%a_tile"},
            {"kind": "vmem_zero", "buf": "%b_tile"},
            {"kind": "enqueue_dma", "sem": 0, "src": "%A", "dst": "%a_tile", "rows": 128, "cols": 128},
            {"kind": "enqueue_dma", "sem": 1, "src": "%B", "dst": "%b_tile", "rows": 128, "cols": 128},
            {"kind": "wait_dma", "sem": 0},
            {"kind": "wait_dma", "sem": 1},
            {"kind": "matmul", "lhs": "%a_tile", "rhs": "%b_tile", "acc": "%c_tile", "m": 128, "n": 128, "k": 128, "accumulate": "(%ki > 0)"},
            {"kind": "enqueue_dma", "sem": 2, "src": "%c_tile", "dst": "%C", "rows": 128, "cols": 128},
            {"kind": "wait_dma", "sem": 2},
        ],
    }
    return mlir, manifest


# ---------------------------------------------------------------------------
# 1. Positive Tests (Validator + Simulator Execution)
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("tpu_arch,profile", [("tpu_v5e", "tpu_v5e@v0"), ("tpu_v6e", "tpu_v6e@v0")])
def test_positive_mosaic_gemm_and_sim(tpu_arch: str, profile: str):
    tile = 128 if tpu_arch == "tpu_v5e" else 256
    mlir, manifest = _gemm_tile_kernel(tpu_arch)

    res = verify_mosaic_dma_manifest(mlir, json.dumps(manifest), tpu_arch=tpu_arch)
    assert res["verified"] is True
    assert res["vmem_allocs_checked"] == 3
    assert res["ops_checked"] == 10

    with tempfile.TemporaryDirectory() as tmp:
        receipt = compile_mosaic_mlir(mlir, profile=profile, out_dir=Path(tmp), manifest=manifest)
        assert receipt["validation"]["manifest_verification"]["verified"] is True

    rng = np.random.default_rng(100 + tile)
    a = (rng.standard_normal((tile, tile)) * 0.25).astype(np.float32)
    b = (rng.standard_normal((tile, tile)) * 0.25).astype(np.float32)
    c = np.zeros((tile, tile), dtype=np.float32)
    out, sim = execute_mosaic_mlir(mlir, {"A": a, "B": b, "C": c}, tpu_arch=tpu_arch)
    ref = round_to_bf16_fp32(a).astype(np.float64) @ round_to_bf16_fp32(b).astype(np.float64)
    assert np.max(np.abs(out["C"].astype(np.float64) - ref)) < 1e-4
    assert sim.stats["mxu_ops"] == 1


def test_positive_kloop_v5e_gemm_and_sim():
    mlir, manifest = _kloop_v5e_gemm_kernel()
    val = validate_mosaic_mlir(mlir, tpu_arch="tpu_v5e", manifest=manifest)
    assert val["manifest_verification"]["verified"] is True

    rng = np.random.default_rng(77)
    a = (rng.standard_normal((128, 256)) * 0.2).astype(np.float32)
    b = (rng.standard_normal((256, 128)) * 0.2).astype(np.float32)
    c = np.zeros((128, 128), dtype=np.float32)
    out, sim = execute_mosaic_mlir(mlir, {"A": a, "B": b, "C": c}, tpu_arch="tpu_v5e")
    ref = round_to_bf16_fp32(a).astype(np.float64) @ round_to_bf16_fp32(b).astype(np.float64)
    assert np.max(np.abs(out["C"].astype(np.float64) - ref)) < 1e-3
    assert sim.stats["mxu_ops"] == 2


# ---------------------------------------------------------------------------
# 2. Tampered-MLIR Negative Controls (>= 9 distinct fail-closed checks)
# ---------------------------------------------------------------------------


def test_neg_altered_vmem_byte_offset_rejected():
    mlir, manifest = _gemm_tile_kernel("tpu_v5e")
    # Shift %c_tile to a different valid 4096B-aligned non-overlapping offset
    tampered = mlir.replace("byte_offset = 65536", "byte_offset = 131072")
    with pytest.raises(MosaicValidationError, match="byte_offset mismatch"):
        verify_mosaic_dma_manifest(tampered, manifest, tpu_arch="tpu_v5e")


def test_neg_dropped_vmem_zero_rejected():
    mlir, manifest = _gemm_tile_kernel("tpu_v5e")
    tampered = mlir.replace("    tpu.vmem_zero %a_tile\n", "")
    with pytest.raises(MosaicValidationError, match="op sequence mismatch"):
        verify_mosaic_dma_manifest(tampered, manifest, tpu_arch="tpu_v5e")


def test_neg_dropped_wait_dma_rejected():
    mlir, manifest = _gemm_tile_kernel("tpu_v5e")
    tampered = mlir.replace("    tpu.wait_dma {sem = 1}\n", "")
    with pytest.raises(MosaicValidationError, match="in flight"):
        verify_mosaic_dma_manifest(tampered, manifest, tpu_arch="tpu_v5e")


def test_neg_mismatched_semaphore_id_rejected():
    mlir, manifest = _gemm_tile_kernel("tpu_v5e")
    # Semantically valid MLIR (sem=0 -> sem=5 on both enqueue and wait), must fail manifest check!
    tampered = mlir.replace("sem = 0", "sem = 5")
    with pytest.raises(MosaicValidationError, match="op sequence mismatch"):
        verify_mosaic_dma_manifest(tampered, manifest, tpu_arch="tpu_v5e")


def test_neg_256x256_matmul_on_v5e_rejected():
    mlir_v6e, manifest_v6e = _gemm_tile_kernel("tpu_v6e")
    tampered_manifest = copy.deepcopy(manifest_v6e)
    tampered_manifest["tpu_arch"] = "tpu_v5e"
    tampered_manifest["mxu_dim"] = 128
    tampered_manifest["vmem_bytes_limit"] = 16777216
    with pytest.raises(MosaicValidationError, match="MXU limit"):
        verify_mosaic_dma_manifest(mlir_v6e, tampered_manifest, tpu_arch="tpu_v5e")


def test_neg_fastmath_fast_rejected():
    mlir, manifest = _gemm_tile_kernel("tpu_v5e")
    tampered = mlir.replace("accumulate = true}", "accumulate = true, fastmath<fast>}")
    with pytest.raises(MosaicValidationError, match="fastmath"):
        verify_mosaic_dma_manifest(tampered, manifest, tpu_arch="tpu_v5e")


def test_neg_extra_unrecorded_vmem_alloc_rejected():
    mlir, manifest = _gemm_tile_kernel("tpu_v5e")
    tampered = mlir.replace(
        "    tpu.enqueue_dma %A",
        "    %rogue = tpu.vmem_alloc {byte_offset = 262144, byte_len = 4096} : memref<8x128xf32, #tpu.vmem>\n    tpu.enqueue_dma %A",
    )
    with pytest.raises(MosaicValidationError, match="VMEM allocation count mismatch"):
        verify_mosaic_dma_manifest(tampered, manifest, tpu_arch="tpu_v5e")


def test_neg_tampered_matmul_accumulate_rejected():
    mlir, manifest = _gemm_tile_kernel("tpu_v5e")
    tampered = mlir.replace("accumulate = true", "accumulate = false")
    with pytest.raises(MosaicValidationError, match="op sequence mismatch"):
        verify_mosaic_dma_manifest(tampered, manifest, tpu_arch="tpu_v5e")


def test_neg_arch_mismatch_manifest_rejected():
    mlir, manifest = _gemm_tile_kernel("tpu_v5e")
    tampered_manifest = copy.deepcopy(manifest)
    tampered_manifest["tpu_arch"] = "tpu_v6e"
    with pytest.raises(MosaicValidationError, match="tpu_arch mismatch"):
        verify_mosaic_dma_manifest(mlir, tampered_manifest, tpu_arch="tpu_v5e")
