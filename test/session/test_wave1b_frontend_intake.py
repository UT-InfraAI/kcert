"""End-to-end Wave 1B front-end intake, lowering, replay, and live A100 GPU tests.

Covers:
1. arith.fptosi & arith.fptoui:
   - f32 -> i32 (arith.fptosi), f32 -> u32 (arith.fptoui), f16 -> i32 (arith.fptosi)
     with ordered NaN/OOB-safe clamps, parallelized with loop.parallelize, replayed
     with Session.replay, built with 0 C7515 warnings, and executed live on A100
     matching bit-exact CPU reference (including NaN, +/-Inf, negative, fractional inputs).
   - f32 -> i64 and f32 -> i8 admission & lowering.
   - Soundness refusals: unclamped fptosi, W1 (i1) target, bf16 source, out-of-range clamp bounds.
2. Multi-dimensional strided memref front-end flattening:
   - 2D memref<16x32xf32> flattened to rank-1 memref<512xf32>, recorded in
     normalization_receipt["memref_flattening"], parallelized with loop.map_rectangular,
     replayed with Session.replay, built with 0 C7515 warnings, and executed live on A100.
   - Strided 2D memref<8x16xf32, strided<[32, 1]>> flattened to rank-1 memref<240xf32>,
     replayed, and executed live on A100 verifying strided pitch-32 layout & padding frame.
   - 3D memref<4x8x16xf32> flattening & admission.
   - Soundness refusals: overlapping strides, non-positive strides, dynamic rank-2 offset.
3. Checked constant-divisor arith.divsi / arith.remsi / arith.divui / arith.remui:
   - Positive and negative constant divisors (7, -5) including INT_MIN and negative dividends,
     parallelized, replayed, built with 0 C7515 warnings, bit-exact on live A100.
   - General constant-divisor arith.divui & arith.remui on arbitrary i32 inputs on live A100.
   - Soundness refusals: divisor 0 and divisor -1 (INT_MIN / -1 overflow).
"""
from __future__ import annotations

import json
import math
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import numpy as np

from kcert import Rejected, Session
from kcert.launch import CompiledPipeline
from kcert.session import DEFAULT_CORE


def _has_a100_gpu() -> bool:
    try:
        import torch

        if not torch.cuda.is_available():
            return False
        major, _ = torch.cuda.get_device_capability(0)
        return major >= 8
    except Exception:
        return False


def _compile_ptx_sm80_check_warnings(manifest_path: Path, stage_id: str, *, allow_serial: bool = False) -> str:
    """Compile stage artifact to PTX and assemble with ptxas -arch=sm_80 -O3 --fmad=false."""
    from kcert.launch import compile_stage_mlir_to_cubin
    from runtime import profiles, toolchain
    from runtime.toolchain import PINS

    pipe = CompiledPipeline.from_build(manifest_path, compile_cubins=False, allow_serial=allow_serial)
    stage_plan = next(s for s in pipe.plan.stages if s.stage_id == stage_id)
    pins = json.loads(PINS.read_text(encoding="utf-8"))
    resolved = profiles.resolve_pins(pins, "a100@v0")
    tools, _, _ = toolchain.backend_toolchain(
        resolved,
        lambda name: profiles.expected_tool_sha256(resolved, name),
        lambda tool: subprocess.run([str(tool), "--version"], check=True, capture_output=True, text=True).stdout,
        tools=("ptxas",),
    )
    ptxas = tools["ptxas"]

    with tempfile.TemporaryDirectory() as tmp:
        compile_stage_mlir_to_cubin(stage_plan, tmp, target="a100@v0")
        ptx_file = Path(tmp) / f"{stage_id}.ptx"
        cubin_file = Path(tmp) / f"{stage_id}.check.cubin"
        proc = subprocess.run(
            [str(ptxas), "-arch=sm_80", "-O3", "--fmad=false", "-o", str(cubin_file), str(ptx_file)],
            capture_output=True,
            text=True,
            check=True,
        )
        return proc.stderr


def _two_buf_contract() -> dict:
    return {
        "schema": "kcert.program-contract/v1",
        "buffers": [
            {"argument": 0, "role": "input", "alignment": 16},
            {"argument": 1, "role": "output", "alignment": 16},
        ],
        "scalars": [],
        "separations": [[0, 1]],
    }


def _three_buf_contract() -> dict:
    return {
        "schema": "kcert.program-contract/v1",
        "buffers": [
            {"argument": 0, "role": "input", "alignment": 16},
            {"argument": 1, "role": "output", "alignment": 16},
            {"argument": 2, "role": "output", "alignment": 16},
        ],
        "scalars": [],
        "separations": [[0, 1], [0, 2], [1, 2]],
    }


def _c_trunc_div(a: int, b: int) -> int:
    q = abs(a) // abs(b)
    return -q if (a < 0) ^ (b < 0) else q


def _c_trunc_rem(a: int, b: int) -> int:
    return a - _c_trunc_div(a, b) * b


@unittest.skipUnless(
    os.environ.get("KCERT_SOURCE_CORE") or DEFAULT_CORE.is_file(),
    "requires extracted public compiler",
)
class Wave1BFrontendIntakeTests(unittest.TestCase):
    # ------------------------------------------------------------------
    # 1. arith.fptosi & arith.fptoui end-to-end tests
    # ------------------------------------------------------------------
    def test_f32_to_i32_fptosi_parallel_replay_gpu(self) -> None:
        n = 128
        mlir = f"""\
module {{
  func.func @f32_to_i32(%x: memref<{n}xf32>, %out: memref<{n}xi32>) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %cN = arith.constant {n} : index
    %lo = arith.constant -10000.0 : f32
    %hi = arith.constant 10000.0 : f32
    scf.for %i = %c0 to %cN step %c1 {{
      %v = memref.load %x[%i] : memref<{n}xf32>
      %ge = arith.cmpf oge, %v, %lo : f32
      %c1v = arith.select %ge, %v, %lo : f32
      %le = arith.cmpf ole, %c1v, %hi : f32
      %clamped = arith.select %le, %c1v, %hi : f32
      %q = arith.fptosi %clamped : f32 to i32
      memref.store %q, %out[%i] : memref<{n}xi32>
    }} {{kcert.id = "main"}}
    return
  }}
}}
"""
        contract = _two_buf_contract()
        s = Session(mlir, contract, target="a100@v0")
        lowered = s.lower("f32_to_i32", "loop.parallelize", at="main", grid=2, block=64)
        self.assertEqual(lowered.stages()[0].state, "lowered")

        # Verify Session.replay produces identical candidate_identity
        replayed = Session.replay(mlir, contract, lowered.recipe())
        self.assertEqual(replayed.candidate_identity, lowered.candidate_identity)

        with tempfile.TemporaryDirectory() as tmp:
            receipt = replayed.build(tmp)
            stderr = _compile_ptx_sm80_check_warnings(receipt.manifest_path, "f32_to_i32")
            self.assertNotIn("C7515", stderr)

            if _has_a100_gpu():
                import torch

                vals = np.linspace(-15000.0, 15000.0, n, dtype=np.float32)
                vals[0] = np.float32("nan")
                vals[1] = np.float32("inf")
                vals[2] = np.float32("-inf")
                vals[3] = np.float32(-0.0)
                vals[4] = np.float32(-3.9)
                vals[5] = np.float32(3.9)
                vals[6] = np.float32(-10000.0)
                vals[7] = np.float32(10000.0)

                ref = np.empty(n, dtype=np.int32)
                for idx, fv in enumerate(vals):
                    f = float(fv)
                    c1v = f if (not math.isnan(f) and f >= -10000.0) else -10000.0
                    clamped = c1v if (not math.isnan(c1v) and c1v <= 10000.0) else 10000.0
                    ref[idx] = int(math.trunc(clamped))

                x_dev = torch.from_numpy(vals).cuda()
                out_dev = torch.empty(n, dtype=torch.int32, device="cuda")
                pipe = CompiledPipeline.from_build(receipt.manifest_path, compile_cubins=True)
                try:
                    pipe.launch({"arg0": x_dev, "arg1": out_dev}, {})
                    torch.cuda.synchronize()
                finally:
                    pipe.close()
                np.testing.assert_array_equal(out_dev.cpu().numpy(), ref)

    def test_f32_to_u32_fptoui_parallel_replay_gpu(self) -> None:
        n = 128
        mlir = f"""\
module {{
  func.func @f32_to_u32(%x: memref<{n}xf32>, %out: memref<{n}xi32>) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %cN = arith.constant {n} : index
    %lo = arith.constant 0.0 : f32
    %hi = arith.constant 100000.0 : f32
    scf.for %i = %c0 to %cN step %c1 {{
      %v = memref.load %x[%i] : memref<{n}xf32>
      %gt = arith.cmpf ogt, %v, %lo : f32
      %c1v = arith.select %gt, %v, %lo : f32
      %le = arith.cmpf ole, %c1v, %hi : f32
      %clamped = arith.select %le, %c1v, %hi : f32
      %q = arith.fptoui %clamped : f32 to i32
      memref.store %q, %out[%i] : memref<{n}xi32>
    }} {{kcert.id = "main"}}
    return
  }}
}}
"""
        contract = _two_buf_contract()
        s = Session(mlir, contract, target="a100@v0")
        lowered = s.lower("f32_to_u32", "loop.parallelize", at="main", grid=2, block=64)
        replayed = Session.replay(mlir, contract, lowered.recipe())
        self.assertEqual(replayed.candidate_identity, lowered.candidate_identity)

        with tempfile.TemporaryDirectory() as tmp:
            receipt = replayed.build(tmp)
            stderr = _compile_ptx_sm80_check_warnings(receipt.manifest_path, "f32_to_u32")
            self.assertNotIn("C7515", stderr)

            if _has_a100_gpu():
                import torch

                vals = np.linspace(-500.0, 120000.0, n, dtype=np.float32)
                vals[0] = np.float32("nan")
                vals[1] = np.float32("-inf")
                vals[2] = np.float32("inf")
                vals[3] = np.float32(-0.5)
                vals[4] = np.float32(42.9)

                ref = np.empty(n, dtype=np.uint32)
                for idx, fv in enumerate(vals):
                    f = float(fv)
                    c1v = f if (not math.isnan(f) and f > 0.0) else 0.0
                    clamped = c1v if (not math.isnan(c1v) and c1v <= 100000.0) else 100000.0
                    ref[idx] = np.uint32(int(math.trunc(clamped)))

                x_dev = torch.from_numpy(vals).cuda()
                out_dev = torch.empty(n, dtype=torch.int32, device="cuda")
                pipe = CompiledPipeline.from_build(receipt.manifest_path, compile_cubins=True)
                try:
                    pipe.launch({"arg0": x_dev, "arg1": out_dev}, {})
                    torch.cuda.synchronize()
                finally:
                    pipe.close()
                got_u32 = out_dev.cpu().numpy().view(np.uint32)
                np.testing.assert_array_equal(got_u32, ref)

    def test_f16_to_i32_fptosi_parallel_replay_gpu(self) -> None:
        n = 128
        mlir = f"""\
module {{
  func.func @f16_to_i32(%x: memref<{n}xf16>, %out: memref<{n}xi32>) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %cN = arith.constant {n} : index
    %lo = arith.constant -1000.0 : f16
    %hi = arith.constant 1000.0 : f16
    scf.for %i = %c0 to %cN step %c1 {{
      %v = memref.load %x[%i] : memref<{n}xf16>
      %ge = arith.cmpf oge, %v, %lo : f16
      %c1v = arith.select %ge, %v, %lo : f16
      %le = arith.cmpf ole, %c1v, %hi : f16
      %clamped = arith.select %le, %c1v, %hi : f16
      %q = arith.fptosi %clamped : f16 to i32
      memref.store %q, %out[%i] : memref<{n}xi32>
    }} {{kcert.id = "main"}}
    return
  }}
}}
"""
        contract = _two_buf_contract()
        s = Session(mlir, contract, target="a100@v0")
        lowered = s.lower("f16_to_i32", "loop.parallelize", at="main", grid=2, block=64)
        replayed = Session.replay(mlir, contract, lowered.recipe())
        self.assertEqual(replayed.candidate_identity, lowered.candidate_identity)

        with tempfile.TemporaryDirectory() as tmp:
            receipt = replayed.build(tmp)
            stderr = _compile_ptx_sm80_check_warnings(receipt.manifest_path, "f16_to_i32")
            self.assertNotIn("C7515", stderr)

            if _has_a100_gpu():
                import torch

                vals = np.linspace(-1500.0, 1500.0, n, dtype=np.float16)
                vals[0] = np.float16("nan")
                vals[1] = np.float16("inf")
                vals[2] = np.float16("-inf")
                vals[3] = np.float16(-7.75)
                vals[4] = np.float16(7.75)

                ref = np.empty(n, dtype=np.int32)
                for idx, hv in enumerate(vals):
                    f = float(hv)
                    c1v = f if (not math.isnan(f) and f >= -1000.0) else -1000.0
                    clamped = c1v if (not math.isnan(c1v) and c1v <= 1000.0) else 1000.0
                    ref[idx] = int(math.trunc(clamped))

                x_dev = torch.from_numpy(vals).cuda()
                out_dev = torch.empty(n, dtype=torch.int32, device="cuda")
                pipe = CompiledPipeline.from_build(receipt.manifest_path, compile_cubins=True)
                try:
                    pipe.launch({"arg0": x_dev, "arg1": out_dev}, {})
                    torch.cuda.synchronize()
                finally:
                    pipe.close()
                np.testing.assert_array_equal(out_dev.cpu().numpy(), ref)

    def test_fptosi_i8_i64_and_soundness_refusals(self) -> None:
        contract = _two_buf_contract()
        # f32 -> i8 with valid [-128.0, 127.0] clamp succeeds
        i8_ok = """\
module {
  func.func @f32_to_i8(%x: memref<32xf32>, %out: memref<32xi8>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %lo = arith.constant -128.0 : f32
    %hi = arith.constant 127.0 : f32
    scf.for %i = %c0 to %c32 step %c1 {
      %v = memref.load %x[%i] : memref<32xf32>
      %ge = arith.cmpf oge, %v, %lo : f32
      %s1 = arith.select %ge, %v, %lo : f32
      %le = arith.cmpf ole, %s1, %hi : f32
      %s2 = arith.select %le, %s1, %hi : f32
      %q = arith.fptosi %s2 : f32 to i8
      memref.store %q, %out[%i] : memref<32xi8>
    } {kcert.id = "main"}
    return
  }
}
"""
        s_i8 = Session(i8_ok, contract, target="a100@v0")
        self.assertEqual(s_i8.lower("f32_to_i8", "loop.parallelize", at="main", grid=1, block=32).stages()[0].state, "lowered")

        # f32 -> i64 with valid clamp succeeds
        i64_ok = """\
module {
  func.func @f32_to_i64(%x: memref<32xf32>, %out: memref<32xi64>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %lo = arith.constant -1000000.0 : f32
    %hi = arith.constant 1000000.0 : f32
    scf.for %i = %c0 to %c32 step %c1 {
      %v = memref.load %x[%i] : memref<32xf32>
      %ge = arith.cmpf oge, %v, %lo : f32
      %s1 = arith.select %ge, %v, %lo : f32
      %le = arith.cmpf ole, %s1, %hi : f32
      %s2 = arith.select %le, %s1, %hi : f32
      %q = arith.fptosi %s2 : f32 to i64
      memref.store %q, %out[%i] : memref<32xi64>
    } {kcert.id = "main"}
    return
  }
}
"""
        s_i64 = Session(i64_ok, contract, target="a100@v0")
        self.assertEqual(s_i64.lower("f32_to_i64", "loop.parallelize", at="main", grid=1, block=32).stages()[0].state, "lowered")

        # Refusal 1: unclamped fptosi (could be NaN/OOB -> Poison) MUST be rejected
        unclamped = """\
module {
  func.func @bad_unclamped(%x: memref<16xf32>, %out: memref<16xi32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    scf.for %i = %c0 to %c16 step %c1 {
      %v = memref.load %x[%i] : memref<16xf32>
      %q = arith.fptosi %v : f32 to i32
      memref.store %q, %out[%i] : memref<16xi32>
    }
    return
  }
}
"""
        with self.assertRaises(Rejected):
            Session(unclamped, contract, target="a100@v0")

        # Refusal 2: W1 (i1) conversion MUST be rejected
        w1_bad = """\
module {
  func.func @bad_w1(%x: memref<16xf32>, %out: memref<16xi32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %z = arith.constant 0.0 : f32
    scf.for %i = %c0 to %c16 step %c1 {
      %b = arith.fptosi %z : f32 to i1
      %e = arith.extui %b : i1 to i32
      memref.store %e, %out[%i] : memref<16xi32>
    }
    return
  }
}
"""
        with self.assertRaises(Rejected):
            Session(w1_bad, contract, target="a100@v0")

        # Refusal 3: bf16 -> i32 MUST be rejected
        bf16_bad = """\
module {
  func.func @bad_bf16(%x: memref<16xbf16>, %out: memref<16xi32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %lo = arith.constant -10.0 : bf16
    %hi = arith.constant 10.0 : bf16
    scf.for %i = %c0 to %c16 step %c1 {
      %v = memref.load %x[%i] : memref<16xbf16>
      %ge = arith.cmpf oge, %v, %lo : bf16
      %s1 = arith.select %ge, %v, %lo : bf16
      %le = arith.cmpf ole, %s1, %hi : bf16
      %s2 = arith.select %le, %s1, %hi : bf16
      %q = arith.fptosi %s2 : bf16 to i32
      memref.store %q, %out[%i] : memref<16xi32>
    }
    return
  }
}
"""
        with self.assertRaises(Rejected):
            Session(bf16_bad, contract, target="a100@v0")

        # Refusal 4: out-of-range clamp bounds for i8 ([-200, 200]) MUST be rejected
        oob_i8 = i8_ok.replace("-128.0", "-200.0").replace("127.0", "200.0")
        with self.assertRaises(Rejected):
            Session(oob_i8, contract, target="a100@v0")

    # ------------------------------------------------------------------
    # 2. Multi-dimensional strided memref flattening end-to-end tests
    # ------------------------------------------------------------------
    def test_2d_memref_flatten_parallel_replay_gpu(self) -> None:
        mlir = """\
module {
  func.func @scale2d(%x: memref<16x32xf32>, %out: memref<16x32xf32>, %rows: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %scale = arith.constant 2.5 : f32
    %bias = arith.constant -1.25 : f32
    scf.for %i = %c0 to %rows step %c1 {
      scf.for %j = %c0 to %c32 step %c1 {
        %v = memref.load %x[%i, %j] : memref<16x32xf32>
        %p = arith.mulf %v, %scale : f32
        %y = arith.addf %p, %bias : f32
        memref.store %y, %out[%i, %j] : memref<16x32xf32>
      }
    } {kcert.id = "rows"}
    return
  }
}
"""
        contract = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input", "alignment": 16},
                {"argument": 1, "role": "output", "alignment": 16},
            ],
            "scalars": [{"argument": 2, "lower": 0, "upper": 16}],
            "separations": [[0, 1]],
        }
        s = Session(mlir, contract, target="a100@v0")
        # Check normalization receipt records exact 2D -> 1D flattening
        flat_log = s.normalization_receipt.get("memref_flattening", [])
        self.assertEqual(len(flat_log), 2)
        self.assertEqual(flat_log[0]["original_type"], "memref<16x32xf32>")
        self.assertEqual(flat_log[0]["flattened_type"], "memref<512xf32>")
        self.assertEqual(flat_log[0]["extents"], [16, 32])
        self.assertEqual(flat_log[0]["strides"], [32, 1])

        lowered = s.lower("scale2d", "loop.map_rectangular", at="rows", integers=[16, 32])
        self.assertEqual(lowered.stages()[0].state, "lowered")

        replayed = Session.replay(mlir, contract, lowered.recipe())
        self.assertEqual(replayed.candidate_identity, lowered.candidate_identity)
        self.assertEqual(replayed.normalization_receipt["memref_flattening"], flat_log)

        with tempfile.TemporaryDirectory() as tmp:
            receipt = replayed.build(tmp)
            stderr = _compile_ptx_sm80_check_warnings(receipt.manifest_path, "scale2d")
            self.assertNotIn("C7515", stderr)

            if _has_a100_gpu():
                import torch

                rng = np.random.default_rng(42)
                x_np = rng.standard_normal((16, 32), dtype=np.float32)
                ref = x_np * np.float32(2.5) + np.float32(-1.25)

                x_dev = torch.from_numpy(x_np.reshape(-1)).cuda()
                out_dev = torch.empty(16 * 32, dtype=torch.float32, device="cuda")
                pipe = CompiledPipeline.from_build(receipt.manifest_path, compile_cubins=True)
                try:
                    pipe.launch({"arg0": x_dev, "arg1": out_dev}, {"arg2": 16})
                    torch.cuda.synchronize()
                finally:
                    pipe.close()
                np.testing.assert_array_equal(out_dev.cpu().numpy().reshape(16, 32), ref)

    def test_2d_strided_memref_flatten_replay_gpu(self) -> None:
        mlir = """\
module {
  func.func @strided2d(%x: memref<8x16xf32, strided<[32, 1]>>, %out: memref<8x16xf32, strided<[32, 1]>>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c8 = arith.constant 8 : index
    %c16 = arith.constant 16 : index
    %three = arith.constant 3.0 : f32
    scf.for %i = %c0 to %c8 step %c1 {
      scf.for %j = %c0 to %c16 step %c1 {
        %v = memref.load %x[%i, %j] : memref<8x16xf32, strided<[32, 1]>>
        %y = arith.addf %v, %three : f32
        memref.store %y, %out[%i, %j] : memref<8x16xf32, strided<[32, 1]>>
      }
    }
    return
  }
}
"""
        contract = _two_buf_contract()
        s = Session(mlir, contract, target="a100@v0")
        flat_log = s.normalization_receipt.get("memref_flattening", [])
        self.assertEqual(len(flat_log), 2)
        self.assertEqual(flat_log[0]["extents"], [8, 16])
        self.assertEqual(flat_log[0]["strides"], [32, 1])
        self.assertEqual(flat_log[0]["flat_extent"], 240)
        self.assertEqual(flat_log[0]["flattened_type"], "memref<240xf32>")

        replayed = Session.replay(mlir, contract, s.recipe())
        self.assertEqual(replayed.candidate_identity, s.candidate_identity)

        with tempfile.TemporaryDirectory() as tmp:
            receipt = replayed.build(tmp, allow_serial=True)
            stderr = _compile_ptx_sm80_check_warnings(receipt.manifest_path, "strided2d", allow_serial=True)
            self.assertNotIn("C7515", stderr)

            if _has_a100_gpu():
                import torch

                backing = np.arange(8 * 32, dtype=np.float32)
                x_flat = backing[:240].copy()
                sentinel = np.full(240, -999.0, dtype=np.float32)

                expected = sentinel.copy()
                for r in range(8):
                    for c in range(16):
                        expected[r * 32 + c] = x_flat[r * 32 + c] + np.float32(3.0)

                x_dev = torch.from_numpy(x_flat).cuda()
                out_dev = torch.from_numpy(sentinel.copy()).cuda()
                pipe = CompiledPipeline.from_build(receipt.manifest_path, compile_cubins=True, allow_serial=True)
                try:
                    pipe.launch({"arg0": x_dev, "arg1": out_dev}, {})
                    torch.cuda.synchronize()
                finally:
                    pipe.close()
                np.testing.assert_array_equal(out_dev.cpu().numpy(), expected)

    def test_3d_memref_and_invalid_stride_refusals(self) -> None:
        contract = _two_buf_contract()
        mlir_3d = """\
module {
  func.func @copy3d(%x: memref<4x8x16xf32>, %out: memref<4x8x16xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c8 = arith.constant 8 : index
    %c16 = arith.constant 16 : index
    scf.for %b = %c0 to %c4 step %c1 {
      scf.for %r = %c0 to %c8 step %c1 {
        scf.for %c = %c0 to %c16 step %c1 {
          %v = memref.load %x[%b, %r, %c] : memref<4x8x16xf32>
          memref.store %v, %out[%b, %r, %c] : memref<4x8x16xf32>
        }
      }
    }
    return
  }
}
"""
        s3d = Session(mlir_3d, contract, target="a100@v0")
        flat_log = s3d.normalization_receipt["memref_flattening"]
        self.assertEqual(flat_log[0]["flattened_type"], "memref<512xf32>")
        self.assertEqual(flat_log[0]["strides"], [128, 16, 1])

        # Overlapping strides (inner span 16 > outer stride 8) MUST be refused
        overlapping = """\
module {
  func.func @bad_overlap(%x: memref<8x16xf32, strided<[8, 1]>>, %out: memref<128xf32>) {
    return
  }
}
"""
        with self.assertRaises(Rejected):
            Session(overlapping, contract, target="a100@v0")

        # Dynamic offset on rank-2 MUST be refused
        dyn_off = """\
module {
  func.func @bad_dyn(%x: memref<8x16xf32, strided<[32, 1], offset: ?>>, %out: memref<240xf32>) {
    return
  }
}
"""
        with self.assertRaises(Rejected):
            Session(dyn_off, contract, target="a100@v0")

    def test_fptosi_clamp_adversarial_refusals(self) -> None:
        contract = _two_buf_contract()

        # Refusal 1: unordered cmpf predicates (uge / ule) pass NaN through -> MUST be rejected
        unordered_clamp = """\
module {
  func.func @bad_unordered(%x: memref<16xf32>, %out: memref<16xi32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %lo = arith.constant -100.0 : f32
    %hi = arith.constant 100.0 : f32
    scf.for %i = %c0 to %c16 step %c1 {
      %v = memref.load %x[%i] : memref<16xf32>
      %ge = arith.cmpf uge, %v, %lo : f32
      %s1 = arith.select %ge, %v, %lo : f32
      %le = arith.cmpf ule, %s1, %hi : f32
      %s2 = arith.select %le, %s1, %hi : f32
      %q = arith.fptosi %s2 : f32 to i32
      memref.store %q, %out[%i] : memref<16xi32>
    }
    return
  }
}
"""
        with self.assertRaises(Rejected):
            Session(unordered_clamp, contract, target="a100@v0")

        # Refusal 2: swapped select operands (select %ge, %lo, %v) -> MUST be rejected
        swapped_select = """\
module {
  func.func @bad_swapped(%x: memref<16xf32>, %out: memref<16xi32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %lo = arith.constant -100.0 : f32
    %hi = arith.constant 100.0 : f32
    scf.for %i = %c0 to %c16 step %c1 {
      %v = memref.load %x[%i] : memref<16xf32>
      %ge = arith.cmpf oge, %v, %lo : f32
      %s1 = arith.select %ge, %lo, %v : f32
      %le = arith.cmpf ole, %s1, %hi : f32
      %s2 = arith.select %le, %s1, %hi : f32
      %q = arith.fptosi %s2 : f32 to i32
      memref.store %q, %out[%i] : memref<16xi32>
    }
    return
  }
}
"""
        with self.assertRaises(Rejected):
            Session(swapped_select, contract, target="a100@v0")

        # Refusal 3: exact fptosi overflow boundary 2147483648.0 (= 2^31) for i32 -> MUST be rejected
        overflow_2p31 = """\
module {
  func.func @bad_2p31(%x: memref<16xf32>, %out: memref<16xi32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %lo = arith.constant -2147483648.0 : f32
    %hi = arith.constant 2147483648.0 : f32
    scf.for %i = %c0 to %c16 step %c1 {
      %v = memref.load %x[%i] : memref<16xf32>
      %ge = arith.cmpf oge, %v, %lo : f32
      %s1 = arith.select %ge, %v, %lo : f32
      %le = arith.cmpf ole, %s1, %hi : f32
      %s2 = arith.select %le, %s1, %hi : f32
      %q = arith.fptosi %s2 : f32 to i32
      memref.store %q, %out[%i] : memref<16xi32>
    }
    return
  }
}
"""
        with self.assertRaises(Rejected):
            Session(overflow_2p31, contract, target="a100@v0")

        # Exact largest representable f32 strictly below 2^31 (2147483520.0 = 2^31 - 128) is accepted
        tight_ok = overflow_2p31.replace("@bad_2p31", "@tight_ok").replace("2147483648.0 : f32", "2147483520.0 : f32")
        # Keep lower bound at exact INT32_MIN = -2147483648.0
        tight_ok = tight_ok.replace("-2147483520.0 : f32", "-2147483648.0 : f32")
        s_tight = Session(tight_ok, contract, target="a100@v0")
        self.assertEqual(s_tight.stages()[0].state, "serial")

    def test_strided_memref_oob_and_adversarial_refusals(self) -> None:
        contract = _two_buf_contract()

        # 1. OOB inner-dim access on strided 2D memref (i in [0, 7), j in [0, 24) on 8x16 stride [32, 1])
        oob_strided = """\
module {
  func.func @bad_strided_oob(%x: memref<8x16xf32, strided<[32, 1]>>, %out: memref<8x16xf32, strided<[32, 1]>>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c7 = arith.constant 7 : index
    %c24 = arith.constant 24 : index
    scf.for %i = %c0 to %c7 step %c1 {
      scf.for %j = %c0 to %c24 step %c1 {
        %v = memref.load %x[%i, %j] : memref<8x16xf32, strided<[32, 1]>>
        memref.store %v, %out[%i, %j] : memref<8x16xf32, strided<[32, 1]>>
      }
    }
    return
  }
}
"""
        with self.assertRaises(Rejected) as ctx_strided:
            Session(oob_strided, contract, target="a100@v0")
        self.assertEqual(ctx_strided.exception.code, "memref_dim_oob")

        # 2. OOB inner-dim aliasing on dense 2D memref (i in [0, 8), j in [0, 64) on 16x32)
        oob_dense = """\
module {
  func.func @bad_dense_oob(%x: memref<16x32xf32>, %out: memref<16x32xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c8 = arith.constant 8 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %c0 to %c8 step %c1 {
      scf.for %j = %c0 to %c64 step %c1 {
        %v = memref.load %x[%i, %j] : memref<16x32xf32>
        memref.store %v, %out[%i, %j] : memref<16x32xf32>
      }
    }
    return
  }
}
"""
        with self.assertRaises(Rejected) as ctx_dense:
            Session(oob_dense, contract, target="a100@v0")
        self.assertEqual(ctx_dense.exception.code, "memref_dim_oob")

        # 3. Rank-1 non-zero offset on standalone kernel MUST be rejected
        rank1_offset = """\
module {
  func.func @bad_r1_off(%x: memref<16xf32, strided<[1], offset: 8>>, %out: memref<16xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    scf.for %i = %c0 to %c16 step %c1 {
      %v = memref.load %x[%i] : memref<16xf32, strided<[1], offset: 8>>
      memref.store %v, %out[%i] : memref<16xf32>
    }
    return
  }
}
"""
        with self.assertRaises(Rejected):
            Session(rank1_offset, contract, target="a100@v0")

        # 4. Negative stride and zero stride MUST be rejected
        for bad_ty in (
            "memref<8x16xf32, strided<[-16, 1]>>",
            "memref<8x16xf32, strided<[0, 1]>>",
            "memref<?x16xf32>",
            "memref<f32>",
        ):
            bad_mlir = f"""\
module {{
  func.func @bad_ty(%x: {bad_ty}, %out: memref<16xf32>) {{
    return
  }}
}}
"""
            with self.subTest(bad_type=bad_ty):
                with self.assertRaises(Rejected):
                    Session(bad_mlir, contract, target="a100@v0")

        # 5. Non-load/store use of flattened memref (memref.dim) MUST be rejected
        bad_use = """\
module {
  func.func @bad_dim_use(%x: memref<16x32xf32>, %out: memref<16xi32>) {
    %c0 = arith.constant 0 : index
    %d = memref.dim %x, %c0 : memref<16x32xf32>
    %di = arith.index_cast %d : index to i32
    memref.store %di, %out[%c0] : memref<16xi32>
    return
  }
}
"""
        with self.assertRaises(Rejected) as ctx_use:
            Session(bad_use, contract, target="a100@v0")
        self.assertEqual(ctx_use.exception.code, "unsupported_memref_use")

        # 6. Rank-1 dynamic offset on standalone kernel & non-zero offset on @pipeline public param MUST be rejected
        rank1_dyn_off = rank1_offset.replace("offset: 8", "offset: ?").replace("@bad_r1_off", "@bad_r1_dyn")
        with self.assertRaises(Rejected):
            Session(rank1_dyn_off, contract, target="a100@v0")

        pipe_off = """\
module {
  func.func @pipeline(%x: memref<16xf32, strided<[1], offset: 8>>, %out: memref<16xf32>) {
    func.call @copy(%x, %out) {kcert.stage = "s0"} : (memref<16xf32, strided<[1], offset: 8>>, memref<16xf32>) -> ()
    return
  }
  func.func @copy(%a: memref<16xf32, strided<[1], offset: 8>>, %b: memref<16xf32>) {
    return
  }
}
"""
        with self.assertRaises(Rejected):
            Session(pipe_off, contract, target="a100@v0")

        # 7. Flattened memref passed through scf.for iter_args MUST be rejected
        bad_iter_arg = """\
module {
  func.func @bad_iter(%x: memref<16x32xf32>, %out: memref<16x32xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %r = scf.for %i = %c0 to %c4 step %c1 iter_args(%m = %x) -> (memref<16x32xf32>) {
      scf.yield %m : memref<16x32xf32>
    }
    return
  }
}
"""
        with self.assertRaises(Rejected):
            Session(bad_iter_arg, contract, target="a100@v0")

    def test_rank1_non_unit_stride_parallel_replay_gpu(self) -> None:
        contract = _two_buf_contract()

        # Part A: strided<[2]> input -> dense output, parallelized with loop.parallelize & replayed on A100
        mlir_par = """\
module {
  func.func @stride2_read(%x: memref<16xf32, strided<[2]>>, %out: memref<16xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %scale = arith.constant 4.0 : f32
    scf.for %i = %c0 to %c16 step %c1 {
      %v = memref.load %x[%i] : memref<16xf32, strided<[2]>>
      %y = arith.mulf %v, %scale : f32
      memref.store %y, %out[%i] : memref<16xf32>
    } {kcert.id = "main"}
    return
  }
}
"""
        s_par = Session(mlir_par, contract, target="a100@v0")
        flat_par = s_par.normalization_receipt.get("memref_flattening", [])
        self.assertEqual(len(flat_par), 1)
        self.assertEqual(flat_par[0]["original_type"], "memref<16xf32, strided<[2]>>")
        self.assertEqual(flat_par[0]["flattened_type"], "memref<31xf32>")
        self.assertEqual(flat_par[0]["extents"], [16])
        self.assertEqual(flat_par[0]["strides"], [2])
        self.assertEqual(flat_par[0]["flat_extent"], 31)

        lowered = s_par.lower("stride2_read", "loop.parallelize", at="main", grid=1, block=16)
        self.assertEqual(lowered.stages()[0].state, "lowered")
        replayed_par = Session.replay(mlir_par, contract, lowered.recipe())
        self.assertEqual(replayed_par.candidate_identity, lowered.candidate_identity)

        with tempfile.TemporaryDirectory() as tmp:
            receipt = replayed_par.build(tmp)
            stderr = _compile_ptx_sm80_check_warnings(receipt.manifest_path, "stride2_read")
            self.assertNotIn("C7515", stderr)

            if _has_a100_gpu():
                import torch

                x_flat = np.arange(31, dtype=np.float32) + np.float32(1.0)
                expected = np.array([x_flat[2 * i] * np.float32(4.0) for i in range(16)], dtype=np.float32)

                x_dev = torch.from_numpy(x_flat).cuda()
                out_dev = torch.empty(16, dtype=torch.float32, device="cuda")
                pipe = CompiledPipeline.from_build(receipt.manifest_path, compile_cubins=True)
                try:
                    pipe.launch({"arg0": x_dev, "arg1": out_dev}, {})
                    torch.cuda.synchronize()
                finally:
                    pipe.close()
                np.testing.assert_array_equal(out_dev.cpu().numpy(), expected)

        # Part B: strided<[2]> input & strided<[2]> output, verifying odd-index padding untouched on A100
        mlir_rw = """\
module {
  func.func @stride2_1d(%x: memref<16xf32, strided<[2]>>, %out: memref<16xf32, strided<[2]>>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %scale = arith.constant 4.0 : f32
    scf.for %i = %c0 to %c16 step %c1 {
      %v = memref.load %x[%i] : memref<16xf32, strided<[2]>>
      %y = arith.mulf %v, %scale : f32
      memref.store %y, %out[%i] : memref<16xf32, strided<[2]>>
    } {kcert.id = "main"}
    return
  }
}
"""
        s_rw = Session(mlir_rw, contract, target="a100@v0")
        flat_rw = s_rw.normalization_receipt.get("memref_flattening", [])
        self.assertEqual(len(flat_rw), 2)
        self.assertEqual(flat_rw[1]["flattened_type"], "memref<31xf32>")
        replayed_rw = Session.replay(mlir_rw, contract, s_rw.recipe())
        self.assertEqual(replayed_rw.candidate_identity, s_rw.candidate_identity)

        with tempfile.TemporaryDirectory() as tmp:
            receipt = replayed_rw.build(tmp, allow_serial=True)
            stderr = _compile_ptx_sm80_check_warnings(receipt.manifest_path, "stride2_1d", allow_serial=True)
            self.assertNotIn("C7515", stderr)

            if _has_a100_gpu():
                import torch

                x_flat = np.arange(31, dtype=np.float32) + np.float32(1.0)
                sentinel = np.full(31, -777.0, dtype=np.float32)
                expected = sentinel.copy()
                for i in range(16):
                    expected[2 * i] = x_flat[2 * i] * np.float32(4.0)

                x_dev = torch.from_numpy(x_flat).cuda()
                out_dev = torch.from_numpy(sentinel.copy()).cuda()
                pipe = CompiledPipeline.from_build(receipt.manifest_path, compile_cubins=True, allow_serial=True)
                try:
                    pipe.launch({"arg0": x_dev, "arg1": out_dev}, {})
                    torch.cuda.synchronize()
                finally:
                    pipe.close()
                np.testing.assert_array_equal(out_dev.cpu().numpy(), expected)

    # ------------------------------------------------------------------
    # 3. Checked constant-divisor arith.divsi / remsi / divui / remui
    # ------------------------------------------------------------------
    def test_checked_divsi_remsi_parallel_replay_gpu(self) -> None:
        n = 128
        mlir = f"""\
module {{
  func.func @divrem_s32(%x: memref<{n}xi32>, %q_out: memref<{n}xi32>, %r_out: memref<{n}xi32>) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %cN = arith.constant {n} : index
    %d_pos = arith.constant 7 : i32
    %d_neg = arith.constant -5 : i32
    scf.for %i = %c0 to %cN step %c1 {{
      %v = memref.load %x[%i] : memref<{n}xi32>
      %q1 = arith.divsi %v, %d_pos : i32
      %r1 = arith.remsi %v, %d_neg : i32
      memref.store %q1, %q_out[%i] : memref<{n}xi32>
      memref.store %r1, %r_out[%i] : memref<{n}xi32>
    }} {{kcert.id = "main"}}
    return
  }}
}}
"""
        contract = _three_buf_contract()
        s = Session(mlir, contract, target="a100@v0")
        lowered = s.lower("divrem_s32", "loop.parallelize", at="main", grid=2, block=64)
        replayed = Session.replay(mlir, contract, lowered.recipe())
        self.assertEqual(replayed.candidate_identity, lowered.candidate_identity)

        with tempfile.TemporaryDirectory() as tmp:
            receipt = replayed.build(tmp)
            stderr = _compile_ptx_sm80_check_warnings(receipt.manifest_path, "divrem_s32")
            self.assertNotIn("C7515", stderr)

            if _has_a100_gpu():
                import torch

                vals = np.arange(-64, 64, dtype=np.int32) * np.int32(13)
                vals[0] = np.int32(-2147483648)  # INT_MIN!
                vals[1] = np.int32(2147483647)   # INT_MAX!
                vals[2] = np.int32(0)
                vals[3] = np.int32(-1)

                ref_q = np.array([_c_trunc_div(int(v), 7) for v in vals], dtype=np.int32)
                ref_r = np.array([_c_trunc_rem(int(v), -5) for v in vals], dtype=np.int32)

                x_dev = torch.from_numpy(vals).cuda()
                q_dev = torch.empty(n, dtype=torch.int32, device="cuda")
                r_dev = torch.empty(n, dtype=torch.int32, device="cuda")
                pipe = CompiledPipeline.from_build(receipt.manifest_path, compile_cubins=True)
                try:
                    pipe.launch({"arg0": x_dev, "arg1": q_dev, "arg2": r_dev}, {})
                    torch.cuda.synchronize()
                finally:
                    pipe.close()
                np.testing.assert_array_equal(q_dev.cpu().numpy(), ref_q)
                np.testing.assert_array_equal(r_dev.cpu().numpy(), ref_r)

    def test_checked_divui_remui_general_i32_gpu(self) -> None:
        n = 128
        mlir = f"""\
module {{
  func.func @divrem_u32(%x: memref<{n}xi32>, %q_out: memref<{n}xi32>, %r_out: memref<{n}xi32>) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %cN = arith.constant {n} : index
    %d = arith.constant 11 : i32
    scf.for %i = %c0 to %cN step %c1 {{
      %v = memref.load %x[%i] : memref<{n}xi32>
      %q = arith.divui %v, %d : i32
      %r = arith.remui %v, %d : i32
      memref.store %q, %q_out[%i] : memref<{n}xi32>
      memref.store %r, %r_out[%i] : memref<{n}xi32>
    }} {{kcert.id = "main"}}
    return
  }}
}}
"""
        contract = _three_buf_contract()
        s = Session(mlir, contract, target="a100@v0")
        lowered = s.lower("divrem_u32", "loop.parallelize", at="main", grid=2, block=64)
        replayed = Session.replay(mlir, contract, lowered.recipe())
        self.assertEqual(replayed.candidate_identity, lowered.candidate_identity)

        with tempfile.TemporaryDirectory() as tmp:
            receipt = replayed.build(tmp)
            stderr = _compile_ptx_sm80_check_warnings(receipt.manifest_path, "divrem_u32")
            self.assertNotIn("C7515", stderr)

            if _has_a100_gpu():
                import torch

                vals_u32 = np.array([0, 1, 10, 11, 12, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF] +
                                    [i * 1234567 for i in range(n - 8)], dtype=np.uint32)
                ref_q = (vals_u32 // np.uint32(11)).astype(np.uint32)
                ref_r = (vals_u32 % np.uint32(11)).astype(np.uint32)

                x_dev = torch.from_numpy(vals_u32.view(np.int32)).cuda()
                q_dev = torch.empty(n, dtype=torch.int32, device="cuda")
                r_dev = torch.empty(n, dtype=torch.int32, device="cuda")
                pipe = CompiledPipeline.from_build(receipt.manifest_path, compile_cubins=True)
                try:
                    pipe.launch({"arg0": x_dev, "arg1": q_dev, "arg2": r_dev}, {})
                    torch.cuda.synchronize()
                finally:
                    pipe.close()
                np.testing.assert_array_equal(q_dev.cpu().numpy().view(np.uint32), ref_q)
                np.testing.assert_array_equal(r_dev.cpu().numpy().view(np.uint32), ref_r)

    def test_divrem_soundness_refusals(self) -> None:
        contract = _two_buf_contract()
        for op_name, divisor in (
            ("arith.divsi", 0),
            ("arith.remsi", 0),
            ("arith.divui", 0),
            ("arith.remui", 0),
            ("arith.divsi", -1),
            ("arith.remsi", -1),
        ):
            mlir = f"""\
module {{
  func.func @bad_div(%x: memref<16xi32>, %out: memref<16xi32>) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %d = arith.constant {divisor} : i32
    scf.for %i = %c0 to %c16 step %c1 {{
      %v = memref.load %x[%i] : memref<16xi32>
      %r = {op_name} %v, %d : i32
      memref.store %r, %out[%i] : memref<16xi32>
    }}
    return
  }}
}}
"""
            with self.subTest(op=op_name, divisor=divisor):
                with self.assertRaises(Rejected):
                    Session(mlir, contract, target="a100@v0")


if __name__ == "__main__":
    unittest.main()
