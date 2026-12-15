"""Verify attention.fused_online_sdpa unlocked on a100@v0 (sm_80).

Covers:
- #31 shape (pairs=8, L=16384, D=32, non-causal tf32_mma)
- #43/#44 shape (pairs=16, L=512, D=96, causal tf32_mma_pruned)
- 4-stage materialized lowering on a100@v0
- Proved emission assurance & A100 device premises (a100_mma_tf32_*)
- mlir-opt + ptxas -arch=sm_80 -O3 --fmad=false with 0 (C7515) warnings
- Live A100 GPU accuracy vs PyTorch FP32 reference and speedup vs unfused
"""
from __future__ import annotations

import math
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

from kcert import Session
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


def _compile_ptx_sm80_check_warnings(manifest_path: Path, stage_id: str) -> str:
    """Lower emitted MLIR to PTX via KCert's pinned toolchain and assemble with
    ptxas -arch=sm_80 -O3 --fmad=false, returning stderr to check for 0 (C7515) warnings."""
    import json
    from kcert.launch import CompiledPipeline, compile_stage_mlir_to_cubin
    from runtime import profiles, toolchain
    from runtime.toolchain import PINS

    pipe = CompiledPipeline.from_build(manifest_path, compile_cubins=False)
    stage_plan = next(s for s in pipe.plan.stages if s.stage_id == stage_id)
    pins = json.loads(PINS.read_text(encoding="utf-8"))
    resolved = profiles.resolve_pins(pins, "a100@v0")
    tools, _, _ = toolchain.backend_toolchain(
        resolved, lambda name: profiles.expected_tool_sha256(resolved, name),
        lambda tool: subprocess.run([str(tool), "--version"], check=True, capture_output=True, text=True).stdout,
        tools=("ptxas",))
    ptxas = tools["ptxas"]

    with tempfile.TemporaryDirectory() as tmp:
        compile_stage_mlir_to_cubin(stage_plan, tmp, target="a100@v0")
        ptx_file = Path(tmp) / f"{stage_id}.ptx"
        cubin_file = Path(tmp) / f"{stage_id}.check.cubin"
        proc = subprocess.run(
            [str(ptxas), "-arch=sm_80", "-O3", "--fmad=false", "-o", str(cubin_file), str(ptx_file)],
            capture_output=True, text=True, check=True,
        )
        return proc.stderr


@unittest.skipUnless(
    os.environ.get("KCERT_SOURCE_CORE") or DEFAULT_CORE.is_file(),
    "requires extracted public compiler",
)
class FusedSdpaA100Tests(unittest.TestCase):
    def _open_scalar_a100(self, pairs: int, length: int, dim: int, *,
                          scale: float | None, causal: bool, variant: str):
        from bench.kernelbench.l1.gemm.sdpa.fused_online import scalar_program, scale_word
        from bench.kernelbench.l1.gemm.sdpa.materialized import MMA_POLICY
        prog = scalar_program(pairs, length, dim, scale=scale, causal=causal,
                              wide_inputs=True, native_mma=True)
        s = Session(prog.mlir, prog.contract, target="a100@v0",
                    allowed_policies=("exact", MMA_POLICY))
        params = dict(pairs=pairs, length=length, dim=dim, variant=variant,
                      causal=causal, wide_inputs=True)
        sw = scale_word(scale)
        if sw is not None:
            params["scale_word"] = sw
        return s.lower("attention", "attention.fused_online_sdpa", names=["attention"], **params)

    def test_a100_lowering_premises_and_materialized(self):
        from bench.kernelbench.l1.gemm.sdpa.materialized import MMA_POLICY, STAGES, program
        exported = program(2, 128, 32, native_mma=True)
        s = Session(exported.mlir, exported.contract, target="a100@v0",
                    allowed_policies=("exact", MMA_POLICY))
        fused = s.lower(STAGES, "attention.fused_online_sdpa", variant="tf32_mma", names=["attention"])
        stage, = fused.stages()
        self.assertEqual(stage.policy, MMA_POLICY)
        assur = fused.emission_assurance(stage.id)
        self.assertEqual(assur["label"], "async-sync-proved")
        self.assertEqual(assur["theorem"], "Kcert.Core.FusedSdpaCompositeEmission.sdpa_emit_proved")
        premises = fused.summary()["device_premises"]
        self.assertIn("a100_mma_tf32_numerical_conformance", premises)
        self.assertIn("mma_tf32_native_responds", premises)
        self.assertNotIn("h100_mma_tf32_numerical_conformance", premises)

    def test_a100_shape31_and_shape43_ptxas_sm80(self):
        cases = [
            ("shape31_L16384_D32", 8, 16384, 32, None, False, "tf32_mma"),
            ("shape43_L512_D96", 16, 512, 96, 1.0 / math.sqrt(96), True, "tf32_mma_pruned"),
        ]
        for label, pairs, length, dim, scale, causal, variant in cases:
            with self.subTest(case=label), tempfile.TemporaryDirectory() as tmp:
                fused = self._open_scalar_a100(pairs, length, dim, scale=scale, causal=causal, variant=variant)
                stage, = fused.stages()
                assur = fused.emission_assurance(stage.id)
                self.assertEqual(assur["label"], "async-sync-proved")
                self.assertEqual(assur["theorem"], "Kcert.Core.FusedSdpaCompositeEmission.sdpa_emit_proved")
                premises = fused.summary()["device_premises"]
                self.assertIn("a100_mma_tf32_numerical_conformance", premises)
                self.assertIn("mma_tf32_native_responds", premises)
                receipt = fused.build(tmp)
                stderr = _compile_ptx_sm80_check_warnings(receipt.manifest_path, stage.id)
                self.assertNotIn("C7515", stderr, f"ptxas warning on {label}: {stderr}")

    @unittest.skipUnless(_has_a100_gpu(), "requires live A100/sm_80+ CUDA GPU")
    def test_a100_live_gpu_accuracy_and_speedup(self):
        import torch
        from kcert.launch import CompiledPipeline

        cases = [
            ("shape31_L16384_D32", 8, 16384, 32, None, False, "tf32_mma", 0.25),
            ("shape43_L512_D96", 16, 512, 96, 1.0 / math.sqrt(96), True, "tf32_mma_pruned", 0.5),
        ]
        torch.manual_seed(0)
        for label, pairs, length, dim, scale, causal, variant, bound in cases:
            with self.subTest(case=label), tempfile.TemporaryDirectory() as tmp:
                fused = self._open_scalar_a100(pairs, length, dim, scale=scale, causal=causal, variant=variant)
                receipt = fused.build(tmp)
                pipe = CompiledPipeline.from_build(receipt.manifest_path, compile_cubins=True)

                # Generate normal-or-zero inputs strictly inside the contract magnitude bound
                q = (torch.rand((pairs, length, dim), device="cuda", dtype=torch.float32) * 2 - 1) * (bound * 0.8)
                k = (torch.rand((pairs, length, dim), device="cuda", dtype=torch.float32) * 2 - 1) * (bound * 0.8)
                v = (torch.rand((pairs, length, dim), device="cuda", dtype=torch.float32) * 2 - 1) * 0.8
                # Avoid subnormals explicitly
                q = torch.where(q.abs() < 1e-6, torch.zeros_like(q), q).contiguous()
                k = torch.where(k.abs() < 1e-6, torch.zeros_like(k), k).contiguous()
                v = v.contiguous()
                out = torch.empty_like(q)

                rows = pairs * length
                prepared = pipe.prepare(
                    {0: q.view(-1), 1: k.view(-1), 2: v.view(-1), 3: out.view(-1)},
                    {4: rows},
                )
                prepared.launch()
                torch.cuda.synchronize()

                # PyTorch FP32 reference (using flash/math SDPA with explicit scale=1.0 when scale is None)
                ref_scale = 1.0 if scale is None else scale
                with torch.backends.cuda.sdp_kernel(enable_flash=False, enable_mem_efficient=True, enable_math=True):
                    ref = torch.nn.functional.scaled_dot_product_attention(
                        q.unsqueeze(1), k.unsqueeze(1), v.unsqueeze(1),
                        is_causal=causal, scale=ref_scale,
                    ).squeeze(1)
                torch.cuda.synchronize()

                max_err = (out - ref).abs().max().item()
                self.assertLess(max_err, 5e-3, f"{label}: max_err={max_err}")

                # Measure speedup vs unfused PyTorch for #43/#44 (and #31)
                def bench(fn, warmup=3, iters=10):
                    for _ in range(warmup):
                        fn()
                    torch.cuda.synchronize()
                    s_ev = torch.cuda.Event(enable_timing=True)
                    e_ev = torch.cuda.Event(enable_timing=True)
                    s_ev.record()
                    for _ in range(iters):
                        fn()
                    e_ev.record()
                    torch.cuda.synchronize()
                    return s_ev.elapsed_time(e_ev) / iters

                kcert_ms = bench(prepared.launch)
                if length <= 512:
                    mask = torch.triu(torch.full((length, length), float("-inf"), device="cuda"), diagonal=1) if causal else None
                    def unfused():
                        sc = torch.bmm(q, k.transpose(1, 2)) * ref_scale
                        if mask is not None:
                            sc = sc + mask
                        pr = torch.softmax(sc, dim=-1)
                        return torch.bmm(pr, v)
                    unfused_ms = bench(unfused)
                    print(f"[A100 {label}] max_err={max_err:.3e}, kcert={kcert_ms:.3f}ms, unfused={unfused_ms:.3f}ms, speedup={unfused_ms/kcert_ms:.2f}x")
                else:
                    # For L=16384, unfused materializes 8*16384*16384*4 = 8 GiB, compare against 1-pair*8 or SDPA math
                    sdpa_ms = bench(lambda: torch.nn.functional.scaled_dot_product_attention(
                        q.unsqueeze(1), k.unsqueeze(1), v.unsqueeze(1),
                        is_causal=causal, scale=ref_scale,
                    ), warmup=2, iters=5)
                    print(f"[A100 {label}] max_err={max_err:.3e}, kcert={kcert_ms:.3f}ms, torch_sdpa={sdpa_ms:.3f}ms")


if __name__ == "__main__":
    unittest.main()
