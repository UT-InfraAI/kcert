"""Verify Wave B Hopper extensions (B2 conv_nhwc_splitk IC % 16 == 0, B3 batched TN & 64x64 WGMMA BMM).

Verifies:
- B2: conv_nhwc_splitk with IC=16 and IC=48 (unit-stride tile_m=256/64, split_k=1/3, and strided stride=2)
  - Proved emission assurance (Kcert.Core.WgmmaConvCompositeEmission.wcs_partials_labelled_native_proved)
  - SWIZZLE_64B TMA descriptors with box[0]=16
  - mlir-opt + ptxas -arch=sm_90a -O3 --fmad=false with 0 (C7515) warnings
- B3: contraction.strided_leaf direct_rne small/batched TN (64x64, 64x128, 128x64)
  - #48 Mamba2 shapes: B=64/128, M=64, N=64, K=64/128 (tile_rows=64, tile_columns=64)
  - #50/#30/#43 Q @ K^T shapes: B=16, M=512, N=512, K=64/96 (tile_rows=64, tile_columns=128 & 128x64)
  - Proved emission assurance (Kcert.Core.WgmmaDirectRneCompositeEmission.small_tn_labelled_native_proved)
  - mlir-opt + ptxas -arch=sm_90a -O3 --fmad=false with 0 (C7515) warnings
"""
from __future__ import annotations

import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

from kcert import Rejected, Session
from kcert.launch import CompiledPipeline, compile_stage_mlir_to_cubin
from kcert.session import DEFAULT_CORE


def _core_exe() -> Path:
    env = os.environ.get("KCERT_SOURCE_CORE")
    return Path(env) if env else DEFAULT_CORE


def _compile_ptx_sm90a_check_warnings(manifest_path: Path, stage_id: str) -> str:
    """Lower emitted MLIR to PTX for h100@v0 (sm_90a) and assemble with ptxas -arch=sm_90a -O3 --fmad=false."""
    from runtime import profiles, toolchain
    from runtime.backend import mlir_nvvm
    from runtime.toolchain import PINS

    pipe = CompiledPipeline.from_build(manifest_path, compile_cubins=False)
    stage_plan = next(s for s in pipe.plan.stages if s.stage_id == stage_id)
    pins = json.loads(PINS.read_text(encoding="utf-8"))
    resolved = profiles.resolve_pins(pins, pins.get("profile", "a100@v0"))
    tools, _, _ = toolchain.backend_toolchain(
        resolved, lambda name: profiles.expected_tool_sha256(resolved, name),
        lambda tool: subprocess.run([str(tool), "--version"], check=True, capture_output=True, text=True).stdout,
        tools=("mlir_opt", "ptxas"))
    mlir_opt, ptxas = tools["mlir_opt"], tools["ptxas"]

    pipeline = mlir_nvvm.lowering_pipeline("baseline", "h100@v0")
    env = dict(os.environ)
    env["PATH"] = str(ptxas.parent) + os.pathsep + env.get("PATH", "")

    with tempfile.TemporaryDirectory() as tmp:
        dest = Path(tmp)
        nvvm_path = dest / f"{stage_id}.nvvm.mlir"
        asm_path = dest / f"{stage_id}.asm.mlir"
        ptx_path = dest / f"{stage_id}.ptx"
        cubin_path = dest / f"{stage_id}.cubin"

        subprocess.run(
            [str(mlir_opt), str(stage_plan.artifact_path), f"--pass-pipeline={pipeline}", "-o", str(nvvm_path)],
            check=True, capture_output=True, env=env,
        )
        if stage_plan.dynamic_smem > 49152:
            mlir_nvvm.externalize_dynamic_shared_memory(nvvm_path)
        if stage_plan.tensor_maps and any(a == "tensormap" for a in stage_plan.argument_abi):
            if stage_plan.tensor_map_passing == "grid-constant":
                mlir_nvvm.grid_constant_tensor_maps(nvvm_path, stage_plan.symbol, list(stage_plan.argument_abi))
        subprocess.run(
            [str(mlir_opt), str(nvvm_path),
             f"--gpu-module-to-binary=format=assembly toolkit={ptxas.parent.parent}",
             "-o", str(asm_path)],
            check=True, capture_output=True, env=env,
        )
        ptx = mlir_nvvm.extract_ptx(asm_path.read_text(encoding="utf-8"))
        ptx_path.write_bytes(ptx)
        proc = subprocess.run(
            [str(ptxas), "-arch=sm_90a", "-O3", "--fmad=false", "-o", str(cubin_path), str(ptx_path)],
            capture_output=True, text=True, check=True, env=env,
        )
        return proc.stderr


def _build_nhwc_conv_session(batch: int, h: int, w: int, ic: int, oc: int,
                             kh: int = 3, kw: int = 3, stride=(1, 1), pad=(1, 1),
                             workspace_words: int = 0) -> Session:
    from bench.export.l3_nhwc import nhwc_out_conv_source
    from bench.kernelbench.l1.conv.conv_standard import nhwc as conv_nhwc
    from bench.kernelbench.l1.conv.conv_standard import workload as conv_workload
    from runtime.export.program_builder import ProgramBuilder

    full = conv_workload.Conv(batch * oc, oc, ic, (h, w), (kh, kw), stride, pad, (1, 1), False)
    src = nhwc_out_conv_source(full, with_bias=False, tail=None)

    builder = ProgramBuilder("nhwc_conv_waveb")
    builder.add_public_buffer("x", full.inputs, "f32", role="input", alignment=16)
    builder.add_public_buffer("w", full.weights, "f32", role="input", alignment=16)
    builder.add_public_buffer("o", full.outputs, "f32", role="output", alignment=16)
    builder.add_separation(0, 2)
    builder.add_separation(1, 2)
    for i in (0, 1):
        builder.add_value_premise({"argument": i, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": 56})
        builder.add_value_premise({"argument": i, "kind": "no-subnormal", "format": "f32"})
    if workspace_words > 0:
        builder.add_internal_buffer("ws", workspace_words, "f32", retain_for_lowering=True)
    builder.add_stage("conv", src, [("buffer", "x"), ("buffer", "w"), ("buffer", "o"), ("const", full.rows)])
    exported = builder.build()
    return Session(
        exported.mlir, exported.contract, target="h100@v0",
        allowed_policies=("exact", "a100-tf32-mma/v1"),
        executable=_core_exe(),
    )


def _build_batched_tn_session(batches: int, m_per_batch: int, n: int, k: int) -> Session:
    from bench.export.l1 import export_l1_kernel
    from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape

    total_rows = batches * m_per_batch
    batch_rows = m_per_batch if batches > 1 else 0
    layout = LayoutShape(total_rows, n, k, "bmm", b_transposed=True, batch_rows=batch_rows)
    contract = layout.contract()
    contract["values"] = [
        clause
        for i in (0, 1)
        for clause in (
            {"argument": i, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": 54},
            {"argument": i, "kind": "no-subnormal", "format": "f32"},
        )
    ]
    exported = export_l1_kernel(layout.source(), contract, stage_id="gemm")
    s = Session(
        exported.mlir, exported.contract, target="h100@v0",
        allowed_policies=("exact", "tf32-rne/v1"),
        executable=_core_exe(),
    )
    return s.lower("gemm", "contraction.ordered_fp32_tiles", integers=[64, 64, 16, 32, 32, 4, 2])


@unittest.skipUnless(
    os.environ.get("KCERT_SOURCE_CORE") or DEFAULT_CORE.is_file(),
    "requires extracted public compiler",
)
class WaveBHopperConvAndBmmTests(unittest.TestCase):
    def test_b2_conv_nhwc_splitk_ic16_and_ic48_ptxas_sm90a(self):
        cases = [
            # (label, B, H, W, IC, OC, KH, KW, stride, pad, tile_m, tile_oc, splits)
            ("squeezenet_ic16_m256", 4, 32, 32, 16, 64, 3, 3, (1, 1), (1, 1), 256, 64, 1),
            ("squeezenet_ic16_m64_sk3", 2, 16, 16, 16, 64, 3, 3, (1, 1), (1, 1), 64, 64, 3),
            ("mobilenet_ic48_m256", 2, 28, 28, 48, 128, 3, 3, (1, 1), (1, 1), 256, 128, 1),
            ("mobilenet_ic48_m64_strided", 2, 28, 28, 48, 64, 3, 3, (2, 2), (1, 1), 64, 64, 1),
            ("mobilenet_ic16_m64_strided", 2, 32, 32, 16, 32, 3, 3, (2, 2), (1, 1), 64, 32, 1),
        ]
        for label, b, h, w, ic, oc, kh, kw, stride, pad, tile_m, tile_oc, splits in cases:
            with self.subTest(case=label), tempfile.TemporaryDirectory() as tmp:
                oh = (h + 2 * pad[0] - kh) // stride[0] + 1
                ow = (w + 2 * pad[1] - kw) // stride[1] + 1
                out_words = b * oh * ow * oc
                ws_words = splits * out_words if splits >= 2 else 0
                s = _build_nhwc_conv_session(b, h, w, ic, oc, kh, kw, stride, pad, workspace_words=ws_words)
                kwargs = dict(
                    variant="conv_nhwc_splitk", grid=64, split_k=splits,
                    tile_m=tile_m, tile_oc=tile_oc, stride_w=stride[1],
                )
                if splits >= 2:
                    kwargs["workspace"] = "ws"
                lowered = s.lower("conv", "contraction.strided_leaf", policy="a100-tf32-mma/v1", **kwargs)
                stages = lowered.stages()
                partials = stages[0]
                assur = lowered.emission_assurance(partials.id)
                self.assertEqual(assur["label"], "async-sync-proved")
                self.assertEqual(
                    assur["theorem"],
                    "Kcert.Core.WgmmaConvCompositeEmission.wcs_partials_labelled_native_proved",
                )
                # Verify SWIZZLE_64B and box[0]=16 in tensor maps
                receipt = lowered.build(tmp)
                manifest = json.loads(receipt.manifest_path.read_text())
                st_meta = next(st for st in manifest["stages"] if st["id"] == partials.id)
                tmaps = st_meta["tensor_maps"]["maps"]
                self.assertEqual(tmaps[0]["box"], [16, tile_m])
                self.assertEqual(tmaps[0]["swizzle"], "64B")
                self.assertEqual(tmaps[1]["box"], [16, 1, tile_oc])
                self.assertEqual(tmaps[1]["swizzle"], "64B")
                # Verify mlir-opt + ptxas -arch=sm_90a -O3 --fmad=false with 0 (C7515) warnings
                stderr = _compile_ptx_sm90a_check_warnings(receipt.manifest_path, partials.id)
                self.assertNotIn("C7515", stderr, f"ptxas warning on {label}: {stderr}")

    def test_b2_conv_nhwc_splitk_still_rejects_ic8(self):
        s = _build_nhwc_conv_session(1, 16, 16, 8, 32, 3, 3, (1, 1), (1, 1))
        with self.assertRaises(Rejected) as ctx:
            s.lower("conv", "contraction.strided_leaf", policy="a100-tf32-mma/v1",
                    variant="conv_nhwc_splitk", grid=16, split_k=1, tile_m=64, tile_oc=32)
        self.assertEqual(ctx.exception.code, "template_refused")

    def test_b3_batched_tn_and_mamba2_64x64_ptxas_sm90a(self):
        cases = [
            # (label, batches, M, N, K, bm, bn)
            ("mamba2_B64_64x64x64", 64, 64, 64, 64, 64, 64),
            ("mamba2_B128_64x64x128", 128, 64, 64, 128, 64, 64),
            ("attn_qkt_B16_512x512x64_64x128", 16, 512, 512, 64, 64, 128),
            ("attn_qkt_B16_512x512x96_128x64", 16, 512, 512, 96, 128, 64),
            ("unbatched_256x256x128_64x64", 1, 256, 256, 128, 64, 64),
        ]
        for label, batches, m, n, k, bm, bn in cases:
            with self.subTest(case=label), tempfile.TemporaryDirectory() as tmp:
                tiled = _build_batched_tn_session(batches, m, n, k)
                lowered = tiled.lower(
                    "gemm", "contraction.strided_leaf", variant="direct_rne",
                    tile_rows=bm, tile_columns=bn, grid=132,
                )
                stage, = lowered.stages()
                assur = lowered.emission_assurance(stage.id)
                self.assertEqual(assur["label"], "async-sync-proved")
                self.assertEqual(
                    assur["theorem"],
                    "Kcert.Core.WgmmaDirectRneCompositeEmission.small_tn_labelled_native_proved",
                )
                self.assertEqual(stage.launch.block, (256 if bm == 64 else 384, 1, 1))
                receipt = lowered.build(tmp)
                stderr = _compile_ptx_sm90a_check_warnings(receipt.manifest_path, stage.id)
                self.assertNotIn("C7515", stderr, f"ptxas warning on {label}: {stderr}")


if __name__ == "__main__":
    unittest.main()
