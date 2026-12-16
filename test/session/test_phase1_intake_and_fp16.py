"""End-to-end Phase 1C intake, lowering, and live A100 GPU tests.

Covers:
1. Float scalar kernel parameters (f32, f16, bf16):
   - f32 affine y[i] = x[i] * alpha + beta admitted, lowered with loop.parallelize,
     built (0 C7515 warnings), and executed live on A100 matching exact FP32 reference.
   - f16 and bf16 scalar parameter kernels admitted, lowered with loop.parallelize,
     and executed live on A100 matching exact bitwise results.
2. Predicated memref.store inside void scf.if:
   - Both explicit `else {}` and single-branch `scf.if %cond { memref.store ... }`
   - Verified through both `_mlir_parser.normalize_source` and `Session`
   - Built (0 C7515 warnings) and executed live on A100 confirming masked elements
     are untouched.
3. FP16 arith.subf (`c[i] = a[i] - b[i]` in f16):
   - Admitted, lowered with loop.parallelize, built (0 C7515 warnings), and executed
     live on A100 verifying exact bitwise FP16 subtraction.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from kcert import Session
from kcert._mlir_parser import normalize_source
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


@unittest.skipUnless(
    os.environ.get("KCERT_SOURCE_CORE") or DEFAULT_CORE.is_file(),
    "requires extracted public compiler",
)
class Phase1IntakeAndFp16Tests(unittest.TestCase):
    def test_f32_scalar_params_affine_end_to_end(self) -> None:
        n = 128
        mlir = f"""\
module {{
  func.func @affine_f32(%x: memref<{n}xf32>, %y: memref<{n}xf32>, %alpha: f32, %beta: f32) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %cN = arith.constant {n} : index
    scf.for %i = %c0 to %cN step %c1 {{
      %v = memref.load %x[%i] : memref<{n}xf32>
      %p = arith.mulf %v, %alpha : f32
      %r = arith.addf %p, %beta : f32
      memref.store %r, %y[%i] : memref<{n}xf32>
    }} {{kcert.id = "main"}}
    return
  }}
}}
"""
        contract = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input"},
                {"argument": 1, "role": "output"},
            ],
            "scalars": [],
            "separations": [[0, 1]],
        }
        s = Session(mlir, contract, target="a100@v0")
        self.assertIn("f32", s.mlir())
        lowered = s.lower("affine_f32", "loop.parallelize", at="main", grid=2, block=64)
        st = lowered.stages()[0]
        self.assertEqual(st.state, "lowered")

        with tempfile.TemporaryDirectory() as tmp:
            receipt = lowered.build(tmp)
            manifest = json.loads(receipt.manifest_path.read_text(encoding="utf-8"))
            self.assertEqual(manifest["stages"][0]["argument_abi"], ["pointer", "pointer", "f32", "f32"])
            stderr = _compile_ptx_sm80_check_warnings(receipt.manifest_path, "affine_f32")
            self.assertNotIn("C7515", stderr)

            if _has_a100_gpu():
                import torch

                torch.manual_seed(101)
                x = torch.randn(n, dtype=torch.float32, device="cuda")
                y = torch.empty(n, dtype=torch.float32, device="cuda")
                alpha = 2.75
                beta = -1.375
                pipe = CompiledPipeline.from_build(receipt.manifest_path)
                try:
                    pipe.launch(buffers={0: x, 1: y}, scalars={2: alpha, 3: beta})
                    torch.cuda.synchronize()
                finally:
                    pipe.close()
                # Exact separate mul + add (matching --fmad=false)
                ref = torch.add(torch.mul(x, torch.tensor(alpha, dtype=torch.float32, device="cuda")),
                                torch.tensor(beta, dtype=torch.float32, device="cuda"))
                self.assertTrue(
                    torch.equal(y.view(torch.uint32), ref.view(torch.uint32)),
                    f"max diff = {(y - ref).abs().max().item()}",
                )

    def test_f16_and_bf16_scalar_params_end_to_end(self) -> None:
        n = 128
        for elem, torch_dtype_name in (("f16", "float16"), ("bf16", "bfloat16")):
            with self.subTest(elem=elem):
                mlir = f"""\
module {{
  func.func @add_scalar_{elem}(%x: memref<{n}x{elem}>, %y: memref<{n}x{elem}>, %bias: {elem}) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %cN = arith.constant {n} : index
    scf.for %i = %c0 to %cN step %c1 {{
      %v = memref.load %x[%i] : memref<{n}x{elem}>
      %r = arith.addf %v, %bias : {elem}
      memref.store %r, %y[%i] : memref<{n}x{elem}>
    }} {{kcert.id = "main"}}
    return
  }}
}}
"""
                contract = {
                    "schema": "kcert.program-contract/v1",
                    "buffers": [
                        {"argument": 0, "role": "input"},
                        {"argument": 1, "role": "output"},
                    ],
                    "scalars": [],
                    "separations": [[0, 1]],
                }
                s = Session(mlir, contract, target="a100@v0")
                lowered = s.lower(f"add_scalar_{elem}", "loop.parallelize", at="main", grid=2, block=64)
                with tempfile.TemporaryDirectory() as tmp:
                    receipt = lowered.build(tmp)
                    manifest = json.loads(receipt.manifest_path.read_text(encoding="utf-8"))
                    self.assertEqual(manifest["stages"][0]["argument_abi"], ["pointer", "pointer", elem])
                    stderr = _compile_ptx_sm80_check_warnings(receipt.manifest_path, f"add_scalar_{elem}")
                    self.assertNotIn("C7515", stderr)

                    if _has_a100_gpu():
                        import torch

                        dtype = getattr(torch, torch_dtype_name)
                        torch.manual_seed(202)
                        x = torch.randn(n, dtype=dtype, device="cuda")
                        y = torch.empty(n, dtype=dtype, device="cuda")
                        bias = -1.5
                        pipe = CompiledPipeline.from_build(receipt.manifest_path)
                        try:
                            pipe.launch(buffers={0: x, 1: y}, scalars={2: bias})
                            torch.cuda.synchronize()
                        finally:
                            pipe.close()
                        ref = x + torch.tensor(bias, dtype=dtype, device="cuda")
                        self.assertTrue(
                            torch.equal(y.view(torch.uint16), ref.view(torch.uint16)),
                            f"{elem} mismatch: max diff = {(y.float() - ref.float()).abs().max().item()}",
                        )

    def test_predicated_store_in_void_scf_if_both_forms(self) -> None:
        n = 64
        single_branch_mlir = f"""\
module {{
  func.func @pred_store_single(%x: memref<{n}xf32>, %y: memref<{n}xf32>) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %cN = arith.constant {n} : index
    %zero = arith.constant 0.0 : f32
    scf.for %i = %c0 to %cN step %c1 {{
      %v = memref.load %x[%i] : memref<{n}xf32>
      %cond = arith.cmpf ogt, %v, %zero : f32
      scf.if %cond {{
        memref.store %v, %y[%i] : memref<{n}xf32>
      }}
    }}
    return
  }}
}}
"""
        explicit_else_mlir = f"""\
module {{
  func.func @pred_store_else(%x: memref<{n}xf32>, %y: memref<{n}xf32>) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %cN = arith.constant {n} : index
    %zero = arith.constant 0.0 : f32
    scf.for %i = %c0 to %cN step %c1 {{
      %v = memref.load %x[%i] : memref<{n}xf32>
      %cond = arith.cmpf ogt, %v, %zero : f32
      scf.if %cond {{
        memref.store %v, %y[%i] : memref<{n}xf32>
      }} else {{
      }}
    }}
    return
  }}
}}
"""
        # Verify _mlir_parser.normalize_source normalizes single-branch void scf.if directly
        gpu_single = f"""\
module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @pred_store_gpu(%x: memref<{n}xf32>, %y: memref<{n}xf32>) kernel {{
      %c0 = arith.constant 0 : index
      %c1 = arith.constant 1 : index
      %cN = arith.constant {n} : index
      %zero = arith.constant 0.0 : f32
      scf.for %i = %c0 to %cN step %c1 {{
        %v = memref.load %x[%i] : memref<{n}xf32>
        %cond = arith.cmpf ogt, %v, %zero : f32
        scf.if %cond {{
          memref.store %v, %y[%i] : memref<{n}xf32>
        }}
      }}
      gpu.return
    }}
  }}
}}
"""
        norm, _ = normalize_source(gpu_single.encode("ascii"))
        for_op = next(op for op in norm["body"]["operations"] if op["name"] == "scf.for")
        if_op = next(op for op in for_op["regions"][0]["operations"] if op["name"] == "scf.if")
        self.assertEqual(len(if_op["regions"]), 2)
        self.assertEqual(if_op["regions"][1]["operations"][-1]["name"], "scf.yield")

        contract = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input"},
                {"argument": 1, "role": "output"},
            ],
            "scalars": [],
            "separations": [[0, 1]],
        }
        for name, mlir in (("pred_store_single", single_branch_mlir), ("pred_store_else", explicit_else_mlir)):
            with self.subTest(variant=name):
                s = Session(mlir, contract, target="a100@v0")
                pretty = s.mlir()
                self.assertIn("scf.if", pretty)
                with tempfile.TemporaryDirectory() as tmp:
                    receipt = s.build(tmp, allow_serial=True)
                    stderr = _compile_ptx_sm80_check_warnings(receipt.manifest_path, name, allow_serial=True)
                    self.assertNotIn("C7515", stderr)

                    if _has_a100_gpu():
                        import torch

                        torch.manual_seed(303)
                        x = torch.randn(n, dtype=torch.float32, device="cuda")
                        # Ensure a mix of positive and non-positive values
                        x[0] = -2.5
                        x[1] = 0.0
                        x[2] = 3.25
                        sentinel = torch.full((n,), -999.0, dtype=torch.float32, device="cuda")
                        y = sentinel.clone()
                        pipe = CompiledPipeline.from_build(receipt.manifest_path, allow_serial=True)
                        try:
                            pipe.launch(buffers={0: x, 1: y})
                            torch.cuda.synchronize()
                        finally:
                            pipe.close()
                        expected = torch.where(x > 0.0, x, sentinel)
                        self.assertTrue(
                            torch.equal(y.view(torch.uint32), expected.view(torch.uint32)),
                            f"{name}: masked positions were modified or positive positions differed",
                        )

    def test_fp16_subf_end_to_end(self) -> None:
        n = 128
        mlir = f"""\
module {{
  func.func @sub_f16(%a: memref<{n}xf16>, %b: memref<{n}xf16>, %c: memref<{n}xf16>) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %cN = arith.constant {n} : index
    scf.for %i = %c0 to %cN step %c1 {{
      %va = memref.load %a[%i] : memref<{n}xf16>
      %vb = memref.load %b[%i] : memref<{n}xf16>
      %d = arith.subf %va, %vb : f16
      memref.store %d, %c[%i] : memref<{n}xf16>
    }} {{kcert.id = "main"}}
    return
  }}
}}
"""
        contract = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input"},
                {"argument": 1, "role": "input"},
                {"argument": 2, "role": "output"},
            ],
            "scalars": [],
            "separations": [[0, 2], [1, 2]],
        }
        s = Session(mlir, contract, target="a100@v0")
        lowered = s.lower("sub_f16", "loop.parallelize", at="main", grid=2, block=64)
        self.assertEqual(lowered.stages()[0].state, "lowered")

        with tempfile.TemporaryDirectory() as tmp:
            receipt = lowered.build(tmp)
            stderr = _compile_ptx_sm80_check_warnings(receipt.manifest_path, "sub_f16")
            self.assertNotIn("C7515", stderr)

            if _has_a100_gpu():
                import torch

                torch.manual_seed(404)
                a = torch.randn(n, dtype=torch.float16, device="cuda")
                b = torch.randn(n, dtype=torch.float16, device="cuda")
                # Include exact edge cases: cancellation, signed zeros
                a[0], b[0] = 1.5, 1.5
                a[1], b[1] = -0.0, 0.0
                c = torch.empty(n, dtype=torch.float16, device="cuda")
                pipe = CompiledPipeline.from_build(receipt.manifest_path)
                try:
                    pipe.launch(buffers={0: a, 1: b, 2: c})
                    torch.cuda.synchronize()
                finally:
                    pipe.close()
                ref = a - b
                self.assertTrue(
                    torch.equal(c.view(torch.uint16), ref.view(torch.uint16)),
                    f"FP16 subf mismatch: max diff = {(c.float() - ref.float()).abs().max().item()}",
                )


if __name__ == "__main__":
    unittest.main()
