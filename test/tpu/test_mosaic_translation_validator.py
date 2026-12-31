#!/usr/bin/env python3
"""Tests for Google TPU Mosaic MLIR DMA Manifest Translation Validator (kcert.tpu-dma-manifest/v1).

Covers:
- Positive Mosaic MLIR kernels (`tpu_v5e` 128x128, `tpu_v6e` 256x256, tiled K-loop GEMM)
  including execution in the physical TPU TensorCore simulator (`mosaic_sim.py`).
- >= 9 tampered-MLIR negative controls verifying fail-closed rejection on any mismatch.
- H7 audit hardening tests:
  * H7.4a: `tpu.enqueue_dma` rank agreement, index arity, and rows/cols bounds (1D & 2D).
  * H7.4b: `tpu.vpu_unary` / `vpu_binary` / `vpu_reduce` / `vpu_scalar` shape, dtype,
    `domain_lo < domain_hi`, and `fill` vs. non-`fill` operand arity checks.
"""
from __future__ import annotations

import copy
import json
from pathlib import Path
import sys
import tempfile
from typing import Any
import unittest
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
TPU_TEST_DIR = Path(__file__).resolve().parent
if str(TPU_TEST_DIR) not in sys.path:
    sys.path.insert(0, str(TPU_TEST_DIR))

from runtime.backend.mosaic_tpu import (  # noqa: E402
    MosaicValidationError,
    compile_mosaic_mlir,
    validate_mosaic_mlir,
    verify_mosaic_dma_manifest,
)
from mosaic_sim import execute_mosaic_mlir, round_to_bf16_fp32  # noqa: E402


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


class TestMosaicTranslationValidator(unittest.TestCase):
    # -----------------------------------------------------------------------
    # 1. Positive Tests (Validator + Simulator Execution)
    # -----------------------------------------------------------------------

    def _run_positive_gemm_and_sim(self, tpu_arch: str, profile: str) -> None:
        tile = 128 if tpu_arch == "tpu_v5e" else 256
        mlir, manifest = _gemm_tile_kernel(tpu_arch)

        res = verify_mosaic_dma_manifest(mlir, json.dumps(manifest), tpu_arch=tpu_arch)
        self.assertTrue(res["verified"])
        self.assertEqual(res["vmem_allocs_checked"], 3)
        self.assertEqual(res["ops_checked"], 10)

        with tempfile.TemporaryDirectory() as tmp:
            receipt = compile_mosaic_mlir(mlir, profile=profile, out_dir=Path(tmp), manifest=manifest)
            self.assertTrue(receipt["validation"]["manifest_verification"]["verified"])

        rng = np.random.default_rng(100 + tile)
        a = (rng.standard_normal((tile, tile)) * 0.25).astype(np.float32)
        b = (rng.standard_normal((tile, tile)) * 0.25).astype(np.float32)
        c = np.zeros((tile, tile), dtype=np.float32)
        out, sim = execute_mosaic_mlir(mlir, {"A": a, "B": b, "C": c}, tpu_arch=tpu_arch)
        ref = round_to_bf16_fp32(a).astype(np.float64) @ round_to_bf16_fp32(b).astype(np.float64)
        self.assertLess(float(np.max(np.abs(out["C"].astype(np.float64) - ref))), 1e-4)
        self.assertEqual(sim.stats["mxu_ops"], 1)

    def test_positive_mosaic_gemm_v5e_and_sim(self):
        self._run_positive_gemm_and_sim("tpu_v5e", "tpu_v5e@v0")

    def test_positive_mosaic_gemm_v6e_and_sim(self):
        self._run_positive_gemm_and_sim("tpu_v6e", "tpu_v6e@v0")

    def test_positive_kloop_v5e_gemm_and_sim(self):
        mlir, manifest = _kloop_v5e_gemm_kernel()
        val = validate_mosaic_mlir(mlir, tpu_arch="tpu_v5e", manifest=manifest)
        self.assertTrue(val["manifest_verification"]["verified"])

        rng = np.random.default_rng(77)
        a = (rng.standard_normal((128, 256)) * 0.2).astype(np.float32)
        b = (rng.standard_normal((256, 128)) * 0.2).astype(np.float32)
        c = np.zeros((128, 128), dtype=np.float32)
        out, sim = execute_mosaic_mlir(mlir, {"A": a, "B": b, "C": c}, tpu_arch="tpu_v5e")
        ref = round_to_bf16_fp32(a).astype(np.float64) @ round_to_bf16_fp32(b).astype(np.float64)
        self.assertLess(float(np.max(np.abs(out["C"].astype(np.float64) - ref))), 1e-3)
        self.assertEqual(sim.stats["mxu_ops"], 2)

    # -----------------------------------------------------------------------
    # 2. Tampered-MLIR Negative Controls (>= 9 distinct fail-closed checks)
    # -----------------------------------------------------------------------

    def test_neg_altered_vmem_byte_offset_rejected(self):
        mlir, manifest = _gemm_tile_kernel("tpu_v5e")
        tampered = mlir.replace("byte_offset = 65536", "byte_offset = 131072")
        with self.assertRaisesRegex(MosaicValidationError, "byte_offset mismatch"):
            verify_mosaic_dma_manifest(tampered, manifest, tpu_arch="tpu_v5e")

    def test_neg_dropped_vmem_zero_rejected(self):
        mlir, manifest = _gemm_tile_kernel("tpu_v5e")
        tampered = mlir.replace("    tpu.vmem_zero %a_tile\n", "")
        with self.assertRaisesRegex(MosaicValidationError, "op sequence mismatch"):
            verify_mosaic_dma_manifest(tampered, manifest, tpu_arch="tpu_v5e")

    def test_neg_dropped_wait_dma_rejected(self):
        mlir, manifest = _gemm_tile_kernel("tpu_v5e")
        tampered = mlir.replace("    tpu.wait_dma {sem = 1}\n", "")
        with self.assertRaisesRegex(MosaicValidationError, "in flight"):
            verify_mosaic_dma_manifest(tampered, manifest, tpu_arch="tpu_v5e")

    def test_neg_mismatched_semaphore_id_rejected(self):
        mlir, manifest = _gemm_tile_kernel("tpu_v5e")
        tampered = mlir.replace("sem = 0", "sem = 5")
        with self.assertRaisesRegex(MosaicValidationError, "op sequence mismatch"):
            verify_mosaic_dma_manifest(tampered, manifest, tpu_arch="tpu_v5e")

    def test_neg_256x256_matmul_on_v5e_rejected(self):
        mlir_v6e, manifest_v6e = _gemm_tile_kernel("tpu_v6e")
        tampered_manifest = copy.deepcopy(manifest_v6e)
        tampered_manifest["tpu_arch"] = "tpu_v5e"
        tampered_manifest["mxu_dim"] = 128
        tampered_manifest["vmem_bytes_limit"] = 16777216
        with self.assertRaisesRegex(MosaicValidationError, "MXU limit"):
            verify_mosaic_dma_manifest(mlir_v6e, tampered_manifest, tpu_arch="tpu_v5e")

    def test_neg_fastmath_fast_rejected(self):
        mlir, manifest = _gemm_tile_kernel("tpu_v5e")
        tampered = mlir.replace("accumulate = true}", "accumulate = true, fastmath<fast>}")
        with self.assertRaisesRegex(MosaicValidationError, "fastmath"):
            verify_mosaic_dma_manifest(tampered, manifest, tpu_arch="tpu_v5e")

    def test_neg_extra_unrecorded_vmem_alloc_rejected(self):
        mlir, manifest = _gemm_tile_kernel("tpu_v5e")
        tampered = mlir.replace(
            "    tpu.enqueue_dma %A",
            "    %rogue = tpu.vmem_alloc {byte_offset = 262144, byte_len = 4096} : memref<8x128xf32, #tpu.vmem>\n    tpu.enqueue_dma %A",
        )
        with self.assertRaisesRegex(MosaicValidationError, "VMEM allocation count mismatch"):
            verify_mosaic_dma_manifest(tampered, manifest, tpu_arch="tpu_v5e")

    def test_neg_tampered_matmul_accumulate_rejected(self):
        mlir, manifest = _gemm_tile_kernel("tpu_v5e")
        tampered = mlir.replace("accumulate = true", "accumulate = false")
        with self.assertRaisesRegex(MosaicValidationError, "op sequence mismatch"):
            verify_mosaic_dma_manifest(tampered, manifest, tpu_arch="tpu_v5e")

    def test_neg_arch_mismatch_manifest_rejected(self):
        mlir, manifest = _gemm_tile_kernel("tpu_v5e")
        tampered_manifest = copy.deepcopy(manifest)
        tampered_manifest["tpu_arch"] = "tpu_v6e"
        with self.assertRaisesRegex(MosaicValidationError, "tpu_arch mismatch"):
            verify_mosaic_dma_manifest(mlir, tampered_manifest, tpu_arch="tpu_v5e")

    # -----------------------------------------------------------------------
    # 3. H7 Audit Hardening Tests (H7.4a, H7.4b)
    # -----------------------------------------------------------------------

    def test_h7_4a_enqueue_dma_bounds_and_rank(self):
        # Positive 1: Valid 1D DMA passes validator AND executes in mosaic_sim.
        dma_1d_ok = """module {
  func.func @copy_1d(%X: memref<128xf32>, %Y: memref<128xf32>) {
    %x = tpu.vmem_alloc {byte_offset = 0, byte_len = 4096} : memref<128xf32, #tpu.vmem>
    tpu.enqueue_dma %X[0], %x[0] {rows = 128, sem = 0}
    tpu.wait_dma {sem = 0}
    tpu.enqueue_dma %x[0], %Y[0] {rows = 128, sem = 1}
    tpu.wait_dma {sem = 1}
    return
  }
}
"""
        self.assertEqual(validate_mosaic_mlir(dma_1d_ok, tpu_arch="tpu_v5e")["kernel_name"], "copy_1d")
        x_in = np.arange(128, dtype=np.float32)
        out, _ = execute_mosaic_mlir(dma_1d_ok, {"X": x_in, "Y": np.zeros(128, dtype=np.float32)}, tpu_arch="tpu_v5e")
        np.testing.assert_array_equal(out["Y"], x_in)

        # Positive 2: Valid 2D sub-tile DMA with constant non-zero offsets.
        dma_2d_sub_ok = """module {
  func.func @subtile_2d(%A: memref<128x128xf32>, %B: memref<128x128xf32>) {
    %t = tpu.vmem_alloc {byte_offset = 0, byte_len = 16384} : memref<64x64xf32, #tpu.vmem>
    tpu.enqueue_dma %A[32, 32], %t[0, 0] {rows = 64, cols = 64, sem = 0}
    tpu.wait_dma {sem = 0}
    tpu.enqueue_dma %t[0, 0], %B[64, 64] {rows = 64, cols = 64, sem = 1}
    tpu.wait_dma {sem = 1}
    return
  }
}
"""
        self.assertEqual(validate_mosaic_mlir(dma_2d_sub_ok, tpu_arch="tpu_v5e")["kernel_name"], "subtile_2d")

        # Negative cases for H7.4a:
        bad_cases: list[tuple[str, str, str]] = [
            (
                "2d_index_arity_1",
                """module {
  func.func @k(%A: memref<128x128xf32>) {
    %t = tpu.vmem_alloc {byte_offset = 0, byte_len = 65536} : memref<128x128xf32, #tpu.vmem>
    tpu.enqueue_dma %A[0], %t[0, 0] {rows = 128, cols = 128, sem = 0}
    tpu.wait_dma {sem = 0}
    return
  }
}
""",
                "index arity",
            ),
            (
                "1d_index_arity_2",
                """module {
  func.func @k(%X: memref<128xf32>) {
    %x = tpu.vmem_alloc {byte_offset = 0, byte_len = 4096} : memref<128xf32, #tpu.vmem>
    tpu.enqueue_dma %X[0, 0], %x[0] {rows = 128, sem = 0}
    tpu.wait_dma {sem = 0}
    return
  }
}
""",
                "index arity",
            ),
            (
                "rank_mismatch_1d_to_2d",
                """module {
  func.func @k(%X: memref<128xf32>) {
    %t = tpu.vmem_alloc {byte_offset = 0, byte_len = 4096} : memref<128x1xf32, #tpu.vmem>
    tpu.enqueue_dma %X[0], %t[0, 0] {rows = 128, sem = 0}
    tpu.wait_dma {sem = 0}
    return
  }
}
""",
                "ranks",
            ),
            (
                "1d_with_cols",
                """module {
  func.func @k(%X: memref<128xf32>) {
    %x = tpu.vmem_alloc {byte_offset = 0, byte_len = 4096} : memref<128xf32, #tpu.vmem>
    tpu.enqueue_dma %X[0], %x[0] {rows = 128, cols = 1, sem = 0}
    tpu.wait_dma {sem = 0}
    return
  }
}
""",
                "1D DMA cannot specify 'cols'",
            ),
            (
                "rows_exceeds_vmem_dim0",
                """module {
  func.func @k(%A: memref<256x128xf32>) {
    %t = tpu.vmem_alloc {byte_offset = 0, byte_len = 65536} : memref<128x128xf32, #tpu.vmem>
    tpu.enqueue_dma %A[0, 0], %t[0, 0] {rows = 256, cols = 128, sem = 0}
    tpu.wait_dma {sem = 0}
    return
  }
}
""",
                "exceeds",
            ),
            (
                "cols_exceeds_vmem_dim1",
                """module {
  func.func @k(%A: memref<128x256xf32>) {
    %t = tpu.vmem_alloc {byte_offset = 0, byte_len = 65536} : memref<128x128xf32, #tpu.vmem>
    tpu.enqueue_dma %A[0, 0], %t[0, 0] {rows = 128, cols = 256, sem = 0}
    tpu.wait_dma {sem = 0}
    return
  }
}
""",
                "exceeds",
            ),
            (
                "rows_exceeds_hbm_dim0",
                """module {
  func.func @k(%A: memref<64x128xf32>) {
    %t = tpu.vmem_alloc {byte_offset = 0, byte_len = 65536} : memref<128x128xf32, #tpu.vmem>
    tpu.enqueue_dma %A[0, 0], %t[0, 0] {rows = 128, cols = 128, sem = 0}
    tpu.wait_dma {sem = 0}
    return
  }
}
""",
                "exceeds",
            ),
            (
                "cols_exceeds_hbm_dim1",
                """module {
  func.func @k(%A: memref<128x64xf32>) {
    %t = tpu.vmem_alloc {byte_offset = 0, byte_len = 65536} : memref<128x128xf32, #tpu.vmem>
    tpu.enqueue_dma %A[0, 0], %t[0, 0] {rows = 128, cols = 128, sem = 0}
    tpu.wait_dma {sem = 0}
    return
  }
}
""",
                "exceeds",
            ),
            (
                "offset_plus_rows_exceeds_dim0",
                """module {
  func.func @k(%A: memref<128x128xf32>) {
    %t = tpu.vmem_alloc {byte_offset = 0, byte_len = 65536} : memref<128x128xf32, #tpu.vmem>
    tpu.enqueue_dma %A[64, 0], %t[0, 0] {rows = 128, cols = 128, sem = 0}
    tpu.wait_dma {sem = 0}
    return
  }
}
""",
                "exceeds",
            ),
            (
                "loop_iv_oob_hbm",
                """module {
  func.func @k(%A: memref<128x128xf32>) {
    %t = tpu.vmem_alloc {byte_offset = 0, byte_len = 65536} : memref<128x128xf32, #tpu.vmem>
    scf.for %mi = 0 to 256 step 128 {
      tpu.enqueue_dma %A[%mi, 0], %t[0, 0] {rows = 128, cols = 128, sem = 0}
      tpu.wait_dma {sem = 0}
    }
    return
  }
}
""",
                "out-of-bounds",
            ),
        ]
        for label, mlir, pat in bad_cases:
            with self.subTest(label=label), self.assertRaisesRegex(MosaicValidationError, pat):
                validate_mosaic_mlir(mlir, tpu_arch="tpu_v5e")

    def test_h7_4b_vpu_unary_shape_dtype_and_domain(self):
        # Positive: cast_bf16 (f32 -> bf16), cast_f32 (bf16 -> f32), same-dtype copy, valid domain.
        unary_ok = """module {
  func.func @unary_ok() {
    %f0 = tpu.vmem_alloc {byte_offset = 0, byte_len = 4096} : memref<16x16xf32, #tpu.vmem>
    %f1 = tpu.vmem_alloc {byte_offset = 4096, byte_len = 4096} : memref<16x16xf32, #tpu.vmem>
    %b0 = tpu.vmem_alloc {byte_offset = 8192, byte_len = 4096} : memref<16x16xbf16, #tpu.vmem>
    %b1 = tpu.vmem_alloc {byte_offset = 12288, byte_len = 4096} : memref<16x16xbf16, #tpu.vmem>
    tpu.vpu_unary %f0, %b0 {op = "cast_bf16"}
    tpu.vpu_unary %b0, %b1 {op = "copy"}
    tpu.vpu_unary %b1, %f1 {op = "cast_f32"}
    tpu.vpu_unary %f1, %f0 {op = "exp", domain_lo = -80.0, domain_hi = 80.0}
    return
  }
}
"""
        self.assertEqual(validate_mosaic_mlir(unary_ok, tpu_arch="tpu_v5e")["kernel_name"], "unary_ok")

        def _wrap_unary(stmt: str) -> str:
            return f"""module {{
  func.func @bad_u() {{
    %f16 = tpu.vmem_alloc {{byte_offset = 0, byte_len = 4096}} : memref<16x16xf32, #tpu.vmem>
    %f16_2 = tpu.vmem_alloc {{byte_offset = 4096, byte_len = 4096}} : memref<16x16xf32, #tpu.vmem>
    %b16 = tpu.vmem_alloc {{byte_offset = 8192, byte_len = 4096}} : memref<16x16xbf16, #tpu.vmem>
    %f8 = tpu.vmem_alloc {{byte_offset = 12288, byte_len = 4096}} : memref<16x8xf32, #tpu.vmem>
    {stmt}
    return
  }}
}}
"""

        bad_unaries = [
            ("copy_bf16_to_f32", 'tpu.vpu_unary %b16, %f16 {op = "copy"}', "dtype mismatch"),
            ("copy_f32_to_bf16", 'tpu.vpu_unary %f16, %b16 {op = "copy"}', "dtype mismatch"),
            ("exp_dtype_mismatch", 'tpu.vpu_unary %b16, %f16 {op = "exp"}', "dtype mismatch"),
            ("cast_bf16_wrong_types", 'tpu.vpu_unary %f16, %f16_2 {op = "cast_bf16"}', "cast_bf16"),
            ("cast_f32_wrong_types", 'tpu.vpu_unary %f16, %b16 {op = "cast_f32"}', "cast_f32"),
            ("shape_mismatch", 'tpu.vpu_unary %f16, %f8 {op = "copy"}', "shape mismatch"),
            ("domain_equal", 'tpu.vpu_unary %f16, %f16_2 {op = "exp", domain_lo = 1.0, domain_hi = 1.0}', "domain_lo < domain_hi"),
            ("domain_inverted", 'tpu.vpu_unary %f16, %f16_2 {op = "rsqrt", domain_lo = 10.0, domain_hi = 1.0}', "domain_lo < domain_hi"),
        ]
        for label, stmt, pat in bad_unaries:
            with self.subTest(label=label), self.assertRaisesRegex(MosaicValidationError, pat):
                validate_mosaic_mlir(_wrap_unary(stmt), tpu_arch="tpu_v5e")

    def test_h7_4b_vpu_binary_and_reduce_shape_and_dtype(self):
        # Positive: broadcast dims of size 1 in vpu_binary + axis 0 & 1 reductions in vpu_reduce.
        ok_mlir = """module {
  func.func @vpu_br_ok() {
    %x = tpu.vmem_alloc {byte_offset = 0, byte_len = 4096} : memref<16x32xf32, #tpu.vmem>
    %y = tpu.vmem_alloc {byte_offset = 4096, byte_len = 4096} : memref<16x32xf32, #tpu.vmem>
    %col = tpu.vmem_alloc {byte_offset = 8192, byte_len = 4096} : memref<16x1xf32, #tpu.vmem>
    %row = tpu.vmem_alloc {byte_offset = 12288, byte_len = 4096} : memref<1x32xf32, #tpu.vmem>
    %col1d = tpu.vmem_alloc {byte_offset = 16384, byte_len = 4096} : memref<16xf32, #tpu.vmem>
    %s1 = tpu.vmem_alloc {byte_offset = 20480, byte_len = 4096} : memref<1xf32, #tpu.vmem>
    tpu.vpu_reduce %x, %col {op = "max", axis = 1}
    tpu.vpu_reduce %x, %row {op = "add", axis = 0}
    tpu.vpu_reduce %x, %col1d {op = "add", axis = 1}
    tpu.vpu_reduce %col1d, %s1 {op = "max", axis = 0}
    tpu.vpu_binary %x, %col, %y {op = "sub"}
    tpu.vpu_binary %y, %row, %x {op = "mul"}
    tpu.vpu_binary %col, %row, %y {op = "add"}
    return
  }
}
"""
        self.assertEqual(validate_mosaic_mlir(ok_mlir, tpu_arch="tpu_v5e")["kernel_name"], "vpu_br_ok")

        def _wrap_br(stmt: str) -> str:
            return f"""module {{
  func.func @bad_br() {{
    %a = tpu.vmem_alloc {{byte_offset = 0, byte_len = 4096}} : memref<16x32xf32, #tpu.vmem>
    %b = tpu.vmem_alloc {{byte_offset = 4096, byte_len = 4096}} : memref<16x16xf32, #tpu.vmem>
    %c = tpu.vmem_alloc {{byte_offset = 8192, byte_len = 4096}} : memref<16x1xf32, #tpu.vmem>
    %d = tpu.vmem_alloc {{byte_offset = 12288, byte_len = 4096}} : memref<16x32xbf16, #tpu.vmem>
    %e = tpu.vmem_alloc {{byte_offset = 16384, byte_len = 4096}} : memref<16x1xbf16, #tpu.vmem>
    %v1d = tpu.vmem_alloc {{byte_offset = 20480, byte_len = 4096}} : memref<16xf32, #tpu.vmem>
    %s1 = tpu.vmem_alloc {{byte_offset = 24576, byte_len = 4096}} : memref<1xf32, #tpu.vmem>
    {stmt}
    return
  }}
}}
"""

        bad_br = [
            ("binary_incompat_shape", 'tpu.vpu_binary %a, %b, %a {op = "add"}', "incompatible operand shapes"),
            ("binary_dst_shape_mismatch", 'tpu.vpu_binary %a, %c, %c {op = "add"}', "output shape mismatch"),
            ("binary_dtype_mismatch", 'tpu.vpu_binary %a, %d, %a {op = "mul"}', "dtype mismatch"),
            ("reduce_bad_dst_shape", 'tpu.vpu_reduce %a, %a {op = "max", axis = 1}', "shape mismatch"),
            ("reduce_wrong_axis_shape", 'tpu.vpu_reduce %a, %c {op = "add", axis = 0}', "shape mismatch"),
            ("reduce_dtype_mismatch", 'tpu.vpu_reduce %a, %e {op = "add", axis = 1}', "dtype mismatch"),
            ("reduce_1d_axis1", 'tpu.vpu_reduce %v1d, %s1 {op = "add", axis = 1}', "invalid for 1D"),
        ]
        for label, stmt, pat in bad_br:
            with self.subTest(label=label), self.assertRaisesRegex(MosaicValidationError, pat):
                validate_mosaic_mlir(_wrap_br(stmt), tpu_arch="tpu_v5e")

    def test_h7_4b_vpu_scalar_fill_arity_shape_and_dtype(self):
        ok_scalar = """module {
  func.func @scalar_ok() {
    %x = tpu.vmem_alloc {byte_offset = 0, byte_len = 4096} : memref<16x16xf32, #tpu.vmem>
    %y = tpu.vmem_alloc {byte_offset = 4096, byte_len = 4096} : memref<16x16xf32, #tpu.vmem>
    tpu.vpu_scalar %x {op = "fill", value = -1.0e30}
    tpu.vpu_scalar %x, %y {op = "mul", value = 0.5}
    return
  }
}
"""
        self.assertEqual(validate_mosaic_mlir(ok_scalar, tpu_arch="tpu_v5e")["kernel_name"], "scalar_ok")

        def _wrap_scalar(stmt: str) -> str:
            return f"""module {{
  func.func @bad_s() {{
    %f16 = tpu.vmem_alloc {{byte_offset = 0, byte_len = 4096}} : memref<16x16xf32, #tpu.vmem>
    %f16_2 = tpu.vmem_alloc {{byte_offset = 4096, byte_len = 4096}} : memref<16x16xf32, #tpu.vmem>
    %f8 = tpu.vmem_alloc {{byte_offset = 8192, byte_len = 4096}} : memref<16x8xf32, #tpu.vmem>
    %b16 = tpu.vmem_alloc {{byte_offset = 12288, byte_len = 4096}} : memref<16x16xbf16, #tpu.vmem>
    {stmt}
    return
  }}
}}
"""

        bad_scalars = [
            ("fill_with_two_operands", 'tpu.vpu_scalar %f16, %f16_2 {op = "fill", value = 0.0}', "strictly 1 operand"),
            ("mul_with_one_operand", 'tpu.vpu_scalar %f16 {op = "mul", value = 2.0}', "strictly 2 operands"),
            ("shape_mismatch", 'tpu.vpu_scalar %f16, %f8 {op = "add", value = 1.0}', "shape mismatch"),
            ("dtype_mismatch", 'tpu.vpu_scalar %b16, %f16 {op = "add", value = 1.0}', "dtype mismatch"),
        ]
        for label, stmt, pat in bad_scalars:
            with self.subTest(label=label), self.assertRaisesRegex(MosaicValidationError, pat):
                validate_mosaic_mlir(_wrap_scalar(stmt), tpu_arch="tpu_v5e")

    # -----------------------------------------------------------------------
    # 5. Adversarial Audit Regression Tests (M-1, M-2.1 .. M-2.6)
    # -----------------------------------------------------------------------

    def test_m1_negative_scf_for_lower_bound_rejected(self):
        for label, hdr in (
            ("neg_tile", "scf.for %i = -128 to 128 step 128 {"),
            ("neg_one", "scf.for %i = -1 to 16 step 1 {"),
        ):
            mlir = f"""module {{
  func.func @neg_lb(%A: memref<128x128xf32>) {{
    %t = tpu.vmem_alloc {{byte_offset = 0, byte_len = 65536}} : memref<128x128xf32, #tpu.vmem>
    {hdr}
      tpu.vmem_zero %t
    }}
    return
  }}
}}
"""
            with self.subTest(label=label), self.assertRaisesRegex(MosaicValidationError, "non-negative"):
                validate_mosaic_mlir(mlir, tpu_arch="tpu_v5e")

    def test_m2_1_hbm_loop_dma_bounds_pocs_rejected(self):
        bad_cases = [
            (
                "rows_256_exceeds_step_128",
                """module {
  func.func @k(%A: memref<256x128xf32>) {
    %t = tpu.vmem_alloc {byte_offset = 0, byte_len = 131072} : memref<256x128xf32, #tpu.vmem>
    scf.for %mi = 0 to 256 step 128 {
      tpu.enqueue_dma %A[%mi, 0], %t[0, 0] {rows = 256, cols = 128, sem = 0}
      tpu.wait_dma {sem = 0}
    }
    return
  }
}
""",
                "exceeds loop step",
            ),
            (
                "rows_256_exceeds_step_1",
                """module {
  func.func @k(%A: memref<256x128xf32>) {
    %t = tpu.vmem_alloc {byte_offset = 0, byte_len = 131072} : memref<256x128xf32, #tpu.vmem>
    scf.for %mi = 0 to 256 step 1 {
      tpu.enqueue_dma %A[%mi, 0], %t[0, 0] {rows = 256, cols = 128, sem = 0}
      tpu.wait_dma {sem = 0}
    }
    return
  }
}
""",
                "exceeds loop step",
            ),
            (
                "shifted_mi_plus_64_overflows_256",
                """module {
  func.func @k(%A: memref<256x128xf32>) {
    %t = tpu.vmem_alloc {byte_offset = 0, byte_len = 65536} : memref<128x128xf32, #tpu.vmem>
    scf.for %mi = 0 to 256 step 128 {
      tpu.enqueue_dma %A[%mi + 64, 0], %t[0, 0] {rows = 128, cols = 128, sem = 0}
      tpu.wait_dma {sem = 0}
    }
    return
  }
}
""",
                "reaches offset 320",
            ),
            (
                "nonzero_start_overflows_256",
                """module {
  func.func @k(%A: memref<256x128xf32>) {
    %t = tpu.vmem_alloc {byte_offset = 0, byte_len = 65536} : memref<128x128xf32, #tpu.vmem>
    scf.for %mi = 64 to 256 step 128 {
      tpu.enqueue_dma %A[%mi, 0], %t[0, 0] {rows = 128, cols = 128, sem = 0}
      tpu.wait_dma {sem = 0}
    }
    return
  }
}
""",
                "reaches offset 320",
            ),
        ]
        for label, mlir, pat in bad_cases:
            with self.subTest(label=label), self.assertRaisesRegex(MosaicValidationError, pat):
                validate_mosaic_mlir(mlir, tpu_arch="tpu_v5e")

        # Positive: legitimate zero-based ragged tiled loop passes cleanly.
        ragged_ok = """module {
  func.func @ragged_ok(%A: memref<70x64xf32>) {
    %t = tpu.vmem_alloc {byte_offset = 0, byte_len = 65536} : memref<128x128xf32, #tpu.vmem>
    scf.for %mi = 0 to 128 step 128 {
      scf.for %ni = 0 to 128 step 128 {
        tpu.enqueue_dma %A[%mi, %ni], %t[0, 0] {rows = 128, cols = 128, sem = 0}
        tpu.wait_dma {sem = 0}
      }
    }
    return
  }
}
"""
        self.assertEqual(validate_mosaic_mlir(ragged_ok, tpu_arch="tpu_v5e")["kernel_name"], "ragged_ok")

    def test_m2_2_dma_missing_rows_or_cols_rejected(self):
        bad_cases = [
            (
                "2d_missing_both",
                """module {
  func.func @k(%A: memref<16x16xf32>) {
    %t = tpu.vmem_alloc {byte_offset = 0, byte_len = 4096} : memref<16x16xf32, #tpu.vmem>
    tpu.enqueue_dma %A[0, 0], %t[0, 0] {sem = 0}
    tpu.wait_dma {sem = 0}
    return
  }
}
""",
                "requires positive integer 'rows'",
            ),
            (
                "2d_missing_cols",
                """module {
  func.func @k(%A: memref<16x16xf32>) {
    %t = tpu.vmem_alloc {byte_offset = 0, byte_len = 4096} : memref<16x16xf32, #tpu.vmem>
    tpu.enqueue_dma %A[0, 0], %t[0, 0] {rows = 16, sem = 0}
    tpu.wait_dma {sem = 0}
    return
  }
}
""",
                "requires positive integer 'cols'",
            ),
            (
                "2d_missing_rows",
                """module {
  func.func @k(%A: memref<16x16xf32>) {
    %t = tpu.vmem_alloc {byte_offset = 0, byte_len = 4096} : memref<16x16xf32, #tpu.vmem>
    tpu.enqueue_dma %A[0, 0], %t[0, 0] {cols = 16, sem = 0}
    tpu.wait_dma {sem = 0}
    return
  }
}
""",
                "requires positive integer 'rows'",
            ),
            (
                "1d_missing_rows",
                """module {
  func.func @k(%A: memref<16xf32>) {
    %t = tpu.vmem_alloc {byte_offset = 0, byte_len = 4096} : memref<16xf32, #tpu.vmem>
    tpu.enqueue_dma %A[0], %t[0] {sem = 0}
    tpu.wait_dma {sem = 0}
    return
  }
}
""",
                "requires positive integer 'rows'",
            ),
        ]
        for label, mlir, pat in bad_cases:
            with self.subTest(label=label), self.assertRaisesRegex(MosaicValidationError, pat):
                validate_mosaic_mlir(mlir, tpu_arch="tpu_v5e")

    def test_m2_3_non_finite_floats_rejected(self):
        stmts = [
            ("domain_hi_inf", 'tpu.vpu_unary %x, %y {op = "exp", domain_lo = -1.0, domain_hi = 1e999}'),
            ("domain_lo_neginf", 'tpu.vpu_unary %x, %y {op = "exp", domain_lo = -1e999, domain_hi = 1.0}'),
            ("scalar_fill_inf", 'tpu.vpu_scalar %x {op = "fill", value = 1e999}'),
            ("scalar_mul_neginf", 'tpu.vpu_scalar %x, %y {op = "mul", value = -1e999}'),
        ]
        for label, stmt in stmts:
            mlir = f"""module {{
  func.func @nonfinite() {{
    %x = tpu.vmem_alloc {{byte_offset = 0, byte_len = 4096}} : memref<16x16xf32, #tpu.vmem>
    %y = tpu.vmem_alloc {{byte_offset = 4096, byte_len = 4096}} : memref<16x16xf32, #tpu.vmem>
    {stmt}
    return
  }}
}}
"""
            with self.subTest(label=label), self.assertRaisesRegex(MosaicValidationError, "non-finite"):
                validate_mosaic_mlir(mlir, tpu_arch="tpu_v5e")

    def test_m2_4_malformed_empty_comma_dma_indices_rejected(self):
        for label, idx_expr in (
            ("empty_middle", "[0, , 0]"),
            ("trailing_comma", "[0, ]"),
            ("leading_comma", "[, 0]"),
            ("empty_brackets", "[]"),
        ):
            mlir = f"""module {{
  func.func @bad_idx(%A: memref<16x16xf32>) {{
    %t = tpu.vmem_alloc {{byte_offset = 0, byte_len = 4096}} : memref<16x16xf32, #tpu.vmem>
    tpu.enqueue_dma %A{idx_expr}, %t[0, 0] {{rows = 16, cols = 16, sem = 0}}
    tpu.wait_dma {{sem = 0}}
    return
  }}
}}
"""
            with self.subTest(label=label), self.assertRaisesRegex(MosaicValidationError, "malformed DMA index list"):
                validate_mosaic_mlir(mlir, tpu_arch="tpu_v5e")

    def test_m2_5_half_domain_and_float_only_unary_on_int_rejected(self):
        # Half-specified domain_lo / domain_hi rejected.
        for label, stmt in (
            ("only_domain_lo", 'tpu.vpu_unary %f0, %f1 {op = "exp", domain_lo = -10.0}'),
            ("only_domain_hi", 'tpu.vpu_unary %f0, %f1 {op = "exp", domain_hi = 10.0}'),
        ):
            mlir = f"""module {{
  func.func @half_dom() {{
    %f0 = tpu.vmem_alloc {{byte_offset = 0, byte_len = 4096}} : memref<16x16xf32, #tpu.vmem>
    %f1 = tpu.vmem_alloc {{byte_offset = 4096, byte_len = 4096}} : memref<16x16xf32, #tpu.vmem>
    {stmt}
    return
  }}
}}
"""
            with self.subTest(label=label), self.assertRaisesRegex(MosaicValidationError, "specified together"):
                validate_mosaic_mlir(mlir, tpu_arch="tpu_v5e")

        # Float-only unary ops rejected on i32 and u32.
        for dtype in ("i32", "u32"):
            for uop in ("exp", "tanh", "rsqrt", "reciprocal", "sqrt"):
                mlir = f"""module {{
  func.func @bad_int_unary() {{
    %x = tpu.vmem_alloc {{byte_offset = 0, byte_len = 4096}} : memref<16x16x{dtype}, #tpu.vmem>
    %y = tpu.vmem_alloc {{byte_offset = 4096, byte_len = 4096}} : memref<16x16x{dtype}, #tpu.vmem>
    tpu.vpu_unary %x, %y {{op = "{uop}"}}
    return
  }}
}}
"""
                with self.subTest(dtype=dtype, uop=uop), self.assertRaisesRegex(
                    MosaicValidationError, "floating-point dtype"
                ):
                    validate_mosaic_mlir(mlir, tpu_arch="tpu_v5e")

        # Positive: copy/neg/abs on i32 remain valid.
        int_ok = """module {
  func.func @int_unary_ok() {
    %x = tpu.vmem_alloc {byte_offset = 0, byte_len = 4096} : memref<16x16xi32, #tpu.vmem>
    %y = tpu.vmem_alloc {byte_offset = 4096, byte_len = 4096} : memref<16x16xi32, #tpu.vmem>
    tpu.vpu_unary %x, %y {op = "copy"}
    tpu.vpu_unary %y, %x {op = "neg"}
    tpu.vpu_unary %x, %y {op = "abs"}
    return
  }
}
"""
        self.assertEqual(validate_mosaic_mlir(int_ok, tpu_arch="tpu_v5e")["kernel_name"], "int_unary_ok")

    def test_m2_6_vmem_self_dma_rejected(self):
        self_dma = """module {
  func.func @bad_self_dma() {
    %x = tpu.vmem_alloc {byte_offset = 0, byte_len = 4096} : memref<16x16xf32, #tpu.vmem>
    tpu.enqueue_dma %x[0, 0], %x[0, 0] {rows = 16, cols = 16, sem = 0}
    tpu.wait_dma {sem = 0}
    return
  }
}
"""
        with self.assertRaisesRegex(MosaicValidationError, "self-DMA"):
            validate_mosaic_mlir(self_dma, tpu_arch="tpu_v5e")

        # Positive: distinct VMEM-to-VMEM DMA passes cleanly.
        distinct_vmem_dma = """module {
  func.func @distinct_vmem_dma() {
    %x = tpu.vmem_alloc {byte_offset = 0, byte_len = 4096} : memref<16x16xf32, #tpu.vmem>
    %y = tpu.vmem_alloc {byte_offset = 4096, byte_len = 4096} : memref<16x16xf32, #tpu.vmem>
    tpu.enqueue_dma %x[0, 0], %y[0, 0] {rows = 16, cols = 16, sem = 0}
    tpu.wait_dma {sem = 0}
    return
  }
}
"""
        self.assertEqual(
            validate_mosaic_mlir(distinct_vmem_dma, tpu_arch="tpu_v5e")["kernel_name"],
            "distinct_vmem_dma",
        )


if __name__ == "__main__":
    unittest.main()
