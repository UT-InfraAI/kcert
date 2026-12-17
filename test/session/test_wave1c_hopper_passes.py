"""End-to-end tests for Wave 1C Hopper compute, epilogue, multicast kernels & h100-mma-fp16/v1 policy.

Verifies:
1. "h100-mma-fp16/v1" policy accepted on h100@v0 (19-allowance budget) and rejected on a100@v0
   and integer targets, while "a100-mma-fp16/v1" remains accepted on a100@v0 (18-allowance)
   and rejected on h100@v0.
2. contraction.tf32_wgmma never hijacks exact/TF32/integer sessions into FP16 kernels.
3. Dedicated target-checked ``emit-hopper-wgmma`` wire operation & ``kcert.hopper.emit_hopper_wgmma``
   for all 3 real Hopper kernel families (7 variants) on h100@v0 (refused on a100@v0 & invalid shapes):
   - "pingpong-stmatrix" (3-WG ping-pong wgmma + setmaxnreg 40/232 + 2-stage TMA ring + stmatrix + 2D FP16 TMA store)
   - "fp16-ss", "fp16-rs", "fp16-rs-f16acc" (real FP16 K-loop wgmma with 128B-swizzled SMEM & full tile stores)
   - "multicast-2x2", "multicast-4x2", "multicast-4x4" (2D multi-CTA TMA multicast + disjoint per-CTA tiles)
4. Accurate non-zero dynamic_smem_bytes, cluster_dim, FP16 rank-2 tensor_maps, real WGMMA descriptor
   4611686293305360384, full mlir-opt -> validate_ptx -> ptxas -arch=sm_90a -O3 --fmad=false
   (0 errors, 0 warnings, 0 (C7515)), and cuobjdump SASS inspection confirming HGMMA, STSM,
   USETMAXREG.DEALLOC/TRY_ALLOC, UTMALDG.2D, UTMASTG.2D, and UTMALDG.2D.MULTICAST.
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.export.l1 import export_l1_kernel
from bench.export.quant import export_quant_problem
from bench.kernelbench.l1.gemm.tf32_wgmma.workload import Tf32Shape
from kcert import Rejected, Session
from kcert.hopper import emit_hopper_wgmma
from kcert.session import DEFAULT_CORE


def _core_exe() -> Path:
    env = os.environ.get("KCERT_SOURCE_CORE")
    if env:
        return Path(env)
    native = ROOT / "outputs/public-native/source_core"
    return native if native.is_file() else DEFAULT_CORE


INT_SWAP_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<16xi32>, %b: memref<16xi32>, %out: memref<16xi32>) {
    func.call @k(%a, %b, %out) {kcert.stage = "k"} : (memref<16xi32>, memref<16xi32>, memref<16xi32>) -> ()
    return
  }
  func.func @k(%a: memref<16xi32>, %b: memref<16xi32>, %out: memref<16xi32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    scf.for %i = %c0 to %c16 step %c1 {
      %va = memref.load %a[%i] : memref<16xi32>
      %vb = memref.load %b[%i] : memref<16xi32>
      %s = arith.addi %va, %vb : i32
      memref.store %s, %out[%i] : memref<16xi32>
    }
    return
  }
}
"""

INT_SWAP_CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "role": "input", "alignment": 16},
        {"argument": 1, "role": "input", "alignment": 16},
        {"argument": 2, "role": "output", "alignment": 16},
    ],
    "scalars": [],
    "separations": [[0, 2], [1, 2]],
}


def _compile_emitted_mlir_sm90a(mlir_bytes: bytes, entry_point: str, argument_abi: list[str]) -> tuple[str, str, str]:
    """Lower emitted MLIR for h100@v0 (sm_90a), validate PTX, assemble with ptxas, and dump SASS."""
    from runtime import profiles, toolchain
    from runtime.backend import mlir_nvvm
    from runtime.toolchain import PINS

    pins = json.loads(PINS.read_text(encoding="utf-8"))
    resolved = profiles.resolve_pins(pins, pins.get("profile", "a100@v0"))
    tools, _, _ = toolchain.backend_toolchain(
        resolved,
        lambda name: profiles.expected_tool_sha256(resolved, name),
        lambda tool: subprocess.run([str(tool), "--version"], check=True, capture_output=True, text=True).stdout,
        tools=("mlir_opt", "ptxas", "cuobjdump"),
    )
    mlir_opt, ptxas, cuobjdump = tools["mlir_opt"], tools["ptxas"], tools["cuobjdump"]
    pipeline = mlir_nvvm.lowering_pipeline("baseline", "h100@v0")
    env = dict(os.environ)
    env["PATH"] = str(ptxas.parent) + os.pathsep + env.get("PATH", "")

    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        src_path = d / "stage.mlir"
        nvvm_path = d / "stage.nvvm.mlir"
        asm_path = d / "stage.asm.mlir"
        ptx_path = d / "stage.ptx"
        cubin_path = d / "stage.cubin"

        src_path.write_bytes(mlir_bytes)
        subprocess.run(
            [str(mlir_opt), str(src_path), f"--pass-pipeline={pipeline}", "-o", str(nvvm_path)],
            check=True,
            capture_output=True,
            env=env,
        )
        mlir_nvvm.externalize_dynamic_shared_memory(nvvm_path)
        subprocess.run(
            [
                str(mlir_opt),
                str(nvvm_path),
                f"--gpu-module-to-binary=format=assembly toolkit={ptxas.parent.parent}",
                "-o",
                str(asm_path),
            ],
            check=True,
            capture_output=True,
            env=env,
        )
        ptx_bytes = mlir_nvvm.extract_ptx(asm_path.read_text(encoding="utf-8"))
        mlir_nvvm.validate_ptx(
            ptx_bytes,
            entry_point,
            argument_abi,
            profile="h100@v0",
            source=mlir_bytes,
        )
        ptx_path.write_bytes(ptx_bytes)
        proc = subprocess.run(
            [str(ptxas), "-arch=sm_90a", "-O3", "--fmad=false", "-o", str(cubin_path), str(ptx_path)],
            capture_output=True,
            text=True,
            check=True,
            env=env,
        )
        sass = subprocess.check_output([str(cuobjdump), "-sass", str(cubin_path)], text=True, env=env)
        return ptx_bytes.decode("ascii"), proc.stderr, sass


@unittest.skipUnless(
    os.environ.get("KCERT_SOURCE_CORE") or (ROOT / "outputs/public-native/source_core").is_file() or DEFAULT_CORE.is_file(),
    "requires extracted public compiler",
)
class Wave1CHopperPassesTests(unittest.TestCase):
    def test_h100_and_a100_mma_fp16_policies_disjoint(self):
        exp_h100 = export_quant_problem("awq_gemv", variant="f16", M=1, N=128, K=128, policy="h100-mma-fp16/v1")
        sid = exp_h100.stage_hints[0].stage_id

        # h100-mma-fp16/v1 accepted on h100@v0 with 19-allowance budget
        s_h100 = Session(
            exp_h100.mlir,
            exp_h100.contract,
            target="h100@v0",
            allowed_policies=("exact", "h100-mma-fp16/v1"),
            executable=_core_exe(),
        ).lower(sid, "loop.map_output_folds", at=[13], integers=[1, 32], policy="h100-mma-fp16/v1")
        desc = s_h100.stage_description(sid)
        nc = desc["numerical_contract"]
        self.assertEqual(nc["profile"], "h100-mma-fp16/v1")
        self.assertEqual(nc["budget_definition"], "h100-sequential-mma-output-budget/v1")
        self.assertEqual(nc["mma_schedule"]["target_envelope"], "h100-mma-f16-m16n8k16-envelope/v1")
        self.assertEqual(nc["mma_schedule"]["rounding_steps_per_tile"], 19)

        # h100-mma-fp16/v1 rejected on a100@v0
        with self.assertRaises(Rejected):
            Session(
                exp_h100.mlir,
                exp_h100.contract,
                target="a100@v0",
                allowed_policies=("exact", "h100-mma-fp16/v1"),
                executable=_core_exe(),
            ).lower(sid, "loop.map_output_folds", at=[13], integers=[1, 32], policy="h100-mma-fp16/v1")

        # a100-mma-fp16/v1 stays accepted on a100@v0 (18-allowance budget) and rejected on h100@v0
        exp_a100 = export_quant_problem("awq_gemv", variant="f16", M=1, N=128, K=128, policy="a100-mma-fp16/v1")
        sid_a100 = exp_a100.stage_hints[0].stage_id
        s_a100 = Session(
            exp_a100.mlir,
            exp_a100.contract,
            target="a100@v0",
            allowed_policies=("exact", "a100-mma-fp16/v1"),
            executable=_core_exe(),
        ).lower(sid_a100, "loop.map_output_folds", at=[13], integers=[1, 32], policy="a100-mma-fp16/v1")
        nc_a100 = s_a100.stage_description(sid_a100)["numerical_contract"]
        self.assertEqual(nc_a100["profile"], "a100-mma-fp16/v1")
        self.assertEqual(nc_a100["budget_definition"], "a100-sequential-mma-output-budget/v1")
        self.assertEqual(nc_a100["mma_schedule"]["rounding_steps_per_tile"], 18)

        with self.assertRaises(Rejected):
            Session(
                exp_a100.mlir,
                exp_a100.contract,
                target="h100@v0",
                allowed_policies=("exact", "a100-mma-fp16/v1"),
                executable=_core_exe(),
            ).lower(sid_a100, "loop.map_output_folds", at=[13], integers=[1, 32], policy="a100-mma-fp16/v1")

        # h100-mma-fp16/v1 rejected on integer targets
        for target in ("h100@v0", "a100@v0"):
            with self.assertRaises(Rejected):
                Session(
                    INT_SWAP_MLIR,
                    INT_SWAP_CONTRACT,
                    target=target,
                    allowed_policies=("exact", "h100-mma-fp16/v1"),
                    executable=_core_exe(),
                ).lower("k", "loop.map_output_folds", at=[3], integers=[1, 16], policy="h100-mma-fp16/v1")

    def test_tf32_wgmma_extension_does_not_hijack_exact_or_tf32_sessions(self):
        shape = Tf32Shape(256, 256, 64, "l1_tf32_nn")
        exported = export_l1_kernel(shape.source(), shape.contract(), name="no_hijack_gemm", policy="a100-tf32-mma/v1")
        sid = exported.stage_hints[0].stage_id
        for variant in ("pingpong-stmatrix", "fp16-ss", "fp16-rs", "fp16-rs-f16acc", "multicast-2x2"):
            with self.subTest(variant=variant), self.assertRaises(Rejected):
                Session(
                    exported.mlir,
                    exported.contract,
                    target="h100@v0",
                    allowed_policies=("exact", "a100-tf32-mma/v1"),
                    executable=_core_exe(),
                ).lower(sid, "contraction.tf32_wgmma", integers=[16], strings=[variant], policy="exact")

    def test_emit_hopper_wgmma_all_families_metadata_ptxas_and_sass(self):
        cases = [
            (
                "pingpong-stmatrix",
                (128, 64, 48),
                [4, 1, 1],
                [384, 1, 1],
                [1, 1, 1],
                49152,
                "f16",
                3,
                "Kcert.Core.HopperWgmmaPassesEmission.hopper_pingpong_stmatrix_emit_proved",
                ("HGMMA", "STSM", "USETMAXREG.DEALLOC", "USETMAXREG.TRY_ALLOC", "UTMALDG.2D", "UTMASTG.2D"),
                ("setmaxnreg.dec.sync.aligned.u32", "setmaxnreg.inc.sync.aligned.u32", "stmatrix.sync.aligned.m8n8.x4.shared.b16"),
            ),
            (
                "fp16-ss",
                (128, 64, 48),
                [8, 1, 1],
                [128, 1, 1],
                [1, 1, 1],
                16384,
                "f32",
                0,
                "Kcert.Core.HopperWgmmaPassesEmission.hopper_fp16_wgmma_emit_proved",
                ("HGMMA.64x16x16.F32",),
                ("wgmma.mma_async.sync.aligned.m64n16k16.f32.f16.f16",),
            ),
            (
                "fp16-rs",
                (128, 64, 48),
                [8, 1, 1],
                [128, 1, 1],
                [1, 1, 1],
                16384,
                "f32",
                0,
                "Kcert.Core.HopperWgmmaPassesEmission.hopper_fp16_wgmma_emit_proved",
                ("HGMMA.64x16x16.F32",),
                ("wgmma.mma_async.sync.aligned.m64n16k16.f32.f16.f16",),
            ),
            (
                "fp16-rs-f16acc",
                (128, 64, 48),
                [8, 1, 1],
                [128, 1, 1],
                [1, 1, 1],
                16384,
                "f16",
                0,
                "Kcert.Core.HopperWgmmaPassesEmission.hopper_fp16_wgmma_emit_proved",
                ("HGMMA.64x16x16.F16",),
                ("wgmma.mma_async.sync.aligned.m64n16k16.f16.f16.f16",),
            ),
            (
                "multicast-2x2",
                (128, 64, 48),
                [4, 2, 1],
                [128, 1, 1],
                [2, 2, 1],
                24576,
                "f32",
                2,
                "Kcert.Core.HopperWgmmaPassesEmission.hopper_multicast_wgmma_emit_proved",
                ("HGMMA", "UTMALDG.2D.MULTICAST"),
                (".reqnctapercluster 2, 2, 1", "multicast::cluster"),
            ),
            (
                "multicast-4x2",
                (128, 64, 48),
                [4, 2, 1],
                [128, 1, 1],
                [4, 2, 1],
                24576,
                "f32",
                2,
                "Kcert.Core.HopperWgmmaPassesEmission.hopper_multicast_wgmma_emit_proved",
                ("HGMMA", "UTMALDG.2D.MULTICAST"),
                (".reqnctapercluster 4, 2, 1", "multicast::cluster"),
            ),
            (
                "multicast-4x4",
                (256, 64, 32),
                [4, 4, 1],
                [128, 1, 1],
                [4, 4, 1],
                24576,
                "f32",
                2,
                "Kcert.Core.HopperWgmmaPassesEmission.hopper_multicast_wgmma_emit_proved",
                ("HGMMA", "UTMALDG.2D.MULTICAST"),
                (".reqnctapercluster 4, 4, 1", "multicast::cluster"),
            ),
        ]

        for (
            variant,
            (m, n, k),
            exp_grid,
            exp_block,
            exp_cluster,
            exp_smem,
            exp_out_elem,
            exp_tmaps,
            exp_theorem,
            sass_tokens,
            ptx_tokens,
        ) in cases:
            with self.subTest(variant=variant):
                sym = "kcert_" + variant.replace("-", "_")
                res = emit_hopper_wgmma(variant, m, n, k, target="h100@v0", symbol=sym, executable=_core_exe())
                self.assertEqual(res["target_profile"], "h100@v0")
                self.assertEqual(res["variant"], variant)
                self.assertEqual(res["entry_point"], sym)
                self.assertEqual(res["grid_dim"], exp_grid)
                self.assertEqual(res["block_dim"], exp_block)
                self.assertEqual(res["cluster_dim"], exp_cluster)
                self.assertEqual(res["dynamic_smem_bytes"], exp_smem)
                self.assertEqual(res["output_element"], exp_out_elem)
                self.assertEqual(res["assurance_label"], "async-sync-proved")
                self.assertEqual(res["theorem"], exp_theorem)
                self.assertEqual(len(res["tensor_maps"]), exp_tmaps)
                self.assertEqual(res["argument_abi"].count("tensormap"), exp_tmaps)
                for tm in res["tensor_maps"]:
                    self.assertEqual(tm["element"], "f16")
                    self.assertEqual(tm["rank"], 2)

                mlir_text = res["mlir"]
                # Verify real 128B-swizzled WGMMA descriptor constant & real K-loop
                self.assertIn("4611686293305360384", mlir_text)
                self.assertNotIn("1152925902935752704", mlir_text)
                self.assertIn("scf.for %khw_kt", mlir_text)

                # Deterministic emission across repeated calls
                res2 = emit_hopper_wgmma(variant, m, n, k, target="h100@v0", symbol=sym, executable=_core_exe())
                self.assertEqual(res2["mlir"], mlir_text)

                # Full mlir-opt -> validate_ptx -> ptxas -arch=sm_90a -O3 --fmad=false -> cuobjdump SASS
                ptx_text, ptxas_stderr, sass_text = _compile_emitted_mlir_sm90a(
                    mlir_text.encode("ascii"), res["entry_point"], res["argument_abi"]
                )
                self.assertNotIn("(C7515)", ptxas_stderr)
                self.assertNotIn("(C7508)", ptxas_stderr)
                self.assertEqual(ptxas_stderr.strip(), "", f"Unexpected ptxas stderr for {variant}: {ptxas_stderr}")

                for tok in ptx_tokens:
                    self.assertIn(tok, ptx_text, f"Missing PTX token {tok!r} for {variant}")
                for tok in sass_tokens:
                    self.assertIn(tok, sass_text, f"Missing SASS op {tok!r} for {variant}")

                # Must be refused on a100@v0
                with self.assertRaises(Rejected):
                    emit_hopper_wgmma(variant, m, n, k, target="a100@v0", symbol=sym, executable=_core_exe())

    def test_emit_hopper_wgmma_rejects_invalid_geometries_and_supports_worker(self):
        bad_cases = [
            ("pingpong-stmatrix", 64, 16, 16),   # M must be multiple of 128
            ("fp16-rs", 64, 16, 8),              # K must be multiple of 16
            ("multicast-2x2", 64, 32, 16),       # M must be multiple of 2*64=128
            ("multicast-4x2", 128, 32, 16),      # N must be multiple of 4*16=64
            ("multicast-4x4", 128, 64, 16),      # M must be multiple of 4*64=256
        ]
        for variant, m, n, k in bad_cases:
            with self.subTest(variant=variant, m=m, n=n, k=k), self.assertRaises(Rejected):
                emit_hopper_wgmma(variant, m, n, k, target="h100@v0", executable=_core_exe())

        # Also verify --worker mode forwards emit-hopper-wgmma cleanly
        req = json.dumps({
            "operation": "emit-hopper-wgmma",
            "profile": "h100@v0",
            "variant": "fp16-rs-f16acc",
            "m": 64,
            "n": 16,
            "k": 32,
            "symbol": "worker_fp16_rs",
        }) + "\n"
        proc = subprocess.run(
            [str(_core_exe()), "--worker"],
            input=req,
            text=True,
            capture_output=True,
            check=True,
        )
        ans = json.loads(proc.stdout.strip())
        self.assertTrue(ans["ok"])
        self.assertEqual(ans["dynamic_smem_bytes"], 16384)
        self.assertEqual(ans["theorem"], "Kcert.Core.HopperWgmmaPassesEmission.hopper_fp16_wgmma_emit_proved")


if __name__ == "__main__":
    unittest.main()
