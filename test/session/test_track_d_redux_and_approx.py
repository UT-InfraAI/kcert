"""End-to-end Track D tests: redux.sync subgroup lowering & scalar approx on live A100.

Verifies:
1. `loop.reduce_i32_subgroup` with optional `strings=["redux"]`:
   - Default `strings=[]` remains 100% unchanged (5 `nvvm.shfl.sync bfly`, theorem
     `tracked_subgroup_emit_proved_sound`).
   - `strings=["redux"]` emits `nvvm.redux.sync add` (0 `nvvm.shfl.sync bfly`, theorem
     `tracked_subgroup_redux_emit_proved_sound`) on both `a100@v0` and `h100@v0`.
   - Invalid string parameters are cleanly rejected (`Rejected`).
   - `Session.replay` reproduces identical candidate identity and byte-for-byte emission.
   - Backend lowering produces PTX containing `redux.sync.add.s32` with 0 `C7515` warnings
     under `ptxas -arch=sm_80 -O3 --fmad=false` (and `sm_90a` for `h100@v0`).
   - Live A100 GPU execution of `redux.sync` matches both the `shfl.sync.bfly` kernel and
     the exact CPU reference bit-for-bit (`0` mismatches).
2. Scalar `fp32-exp-approx/v1` end-to-end admission, lowering, PTX build (0 `C7515`
   warnings), `Session.replay`, and live A100 GPU execution within the certified bound.
"""
from __future__ import annotations

import json
import math
import os
from pathlib import Path
import random
import shutil
import struct
import subprocess
import tempfile
import unittest

from bench.export.quant import export_quant_problem
from bench.quant.bitnet_ternary import suite as bn_suite
from kcert import Rejected, Session
from kcert.launch import CompiledPipeline, compile_stage_mlir_to_cubin
from kcert.session import DEFAULT_CORE


def _core_exe() -> Path:
    env = os.environ.get("KCERT_SOURCE_CORE")
    return Path(env) if env else DEFAULT_CORE


def _has_a100_gpu() -> bool:
    try:
        import torch

        if not torch.cuda.is_available():
            return False
        major, _ = torch.cuda.get_device_capability(0)
        return major >= 8
    except Exception:
        return False


def _compile_ptx_and_check(
    manifest_path: Path, stage_id: str, *, target: str = "a100@v0", mlir_bytes: bytes | None = None
) -> tuple[str, str]:
    """Compile stage MLIR to PTX and assemble with ptxas, returning (ptx_text, ptxas_stderr)."""
    from runtime import profiles, toolchain
    from runtime.toolchain import PINS

    pipe = CompiledPipeline.from_build(manifest_path, compile_cubins=False)
    stage_plan = next(s for s in pipe.plan.stages if s.stage_id == stage_id)
    sm_target = profiles.profile(target)["sm_target"]
    if target == "a100@v0":
        pins = json.loads(PINS.read_text(encoding="utf-8"))
        resolved = profiles.resolve_pins(pins, target)
        tools, _, _ = toolchain.backend_toolchain(
            resolved,
            lambda name: profiles.expected_tool_sha256(resolved, name),
            lambda tool: subprocess.run([str(tool), "--version"], check=True, capture_output=True, text=True).stdout,
            tools=("ptxas",),
        )
        ptxas = str(tools["ptxas"])
        with tempfile.TemporaryDirectory() as tmp:
            compile_stage_mlir_to_cubin(stage_plan, tmp, target=target)
            ptx_file = Path(tmp) / f"{stage_id}.ptx"
            cubin_file = Path(tmp) / f"{stage_id}.check.cubin"
            proc = subprocess.run(
                [ptxas, f"-arch={sm_target}", "-O3", "--fmad=false", "-o", str(cubin_file), str(ptx_file)],
                capture_output=True,
                text=True,
                check=True,
            )
            return ptx_file.read_text(encoding="utf-8"), proc.stderr
    else:
        from runtime.backend.mlir_nvvm import extract_ptx, profile_lowering_pipeline

        mlir_opt = shutil.which("mlir-opt")
        ptxas = shutil.which("ptxas") or "/usr/local/cuda/bin/ptxas"
        assert mlir_opt is not None, "mlir-opt required on PATH"
        assert mlir_bytes is not None, "mlir_bytes required for non-a100 target"
        pipeline = profile_lowering_pipeline(target)
        with tempfile.TemporaryDirectory() as tmp:
            mlir_in = Path(tmp) / f"{stage_id}.mlir"
            mlir_in.write_bytes(mlir_bytes)
            p1 = subprocess.run(
                [mlir_opt, str(mlir_in), f"--pass-pipeline={pipeline}"],
                capture_output=True,
                text=True,
                check=True,
            )
            p2 = subprocess.run(
                [mlir_opt, "--gpu-module-to-binary=format=isa"],
                input=p1.stdout,
                capture_output=True,
                text=True,
                check=True,
            )
            ptx_bytes = extract_ptx(p2.stdout)
            ptx_file = Path(tmp) / f"{stage_id}.ptx"
            cubin_file = Path(tmp) / f"{stage_id}.check.cubin"
            ptx_file.write_bytes(ptx_bytes)
            proc = subprocess.run(
                [ptxas, f"-arch={sm_target}", "-O3", "--fmad=false", "-o", str(cubin_file), str(ptx_file)],
                capture_output=True,
                text=True,
                check=True,
            )
            return ptx_bytes.decode("utf-8"), proc.stderr


@unittest.skipUnless(
    os.environ.get("KCERT_SOURCE_CORE") or DEFAULT_CORE.is_file(),
    "requires extracted public compiler",
)
class TrackDReduxAndApproxTests(unittest.TestCase):
    def test_subgroup_redux_vs_shfl_admission_emission_replay_and_a100_gpu(self) -> None:
        exe = _core_exe()
        n, k = 64, 1024
        exp = export_quant_problem("bitnet_ternary", n=n, k=k)

        for profile in ("a100@v0", "h100@v0"):
            device = f"test-{profile}"
            with self.subTest(profile=profile):
                base = exp.open_session(target=profile, device=device, executable=exe)
                sid = base.stages()[0].id

                # Invalid string requests must be refused
                with self.assertRaises(Rejected):
                    base.lower(sid, "loop.reduce_i32_subgroup", at=[], integers=[32], strings=["bogus"])
                with self.assertRaises(Rejected):
                    base.lower(sid, "loop.reduce_i32_subgroup", at=[], integers=[32], strings=["redux", "extra"])

                # Default mode (strings=[]) stays 100% unchanged: 5 shfl.sync.bfly
                s_shfl = base.lower(sid, "loop.reduce_i32_subgroup", at=[], integers=[32])
                self.assertEqual(s_shfl.stages()[0].state, "lowered")
                self.assertEqual(
                    s_shfl.emission_assurance(sid),
                    {
                        "label": "proved",
                        "theorem": "Kcert.Core.WarpSubgroupEmission.tracked_subgroup_emit_proved_sound",
                    },
                )
                shfl_mlir = s_shfl.emit_one(sid)
                self.assertEqual(shfl_mlir.count(b"nvvm.shfl.sync bfly"), 5)
                self.assertEqual(shfl_mlir.count(b"nvvm.redux.sync"), 0)

                # New redux.sync mode (strings=["redux"]): 1 nvvm.redux.sync add
                s_redux = base.lower(sid, "loop.reduce_i32_subgroup", at=[], integers=[32], strings=["redux"])
                self.assertEqual(s_redux.stages()[0].state, "lowered")
                self.assertNotEqual(s_redux.candidate_identity, s_shfl.candidate_identity)
                self.assertEqual(
                    s_redux.emission_assurance(sid),
                    {
                        "label": "proved",
                        "theorem": "Kcert.Core.WarpSubgroupEmission.tracked_subgroup_redux_emit_proved_sound",
                    },
                )
                redux_mlir = s_redux.emit_one(sid)
                self.assertEqual(redux_mlir.count(b"nvvm.redux.sync add"), 1)
                self.assertEqual(redux_mlir.count(b"nvvm.shfl.sync bfly"), 0)

                # Deterministic Session.replay
                replayed = Session.replay(exp.mlir, exp.contract, s_redux.recipe(), device=device, executable=exe)
                self.assertEqual(replayed.candidate_identity, s_redux.candidate_identity)
                self.assertEqual(replayed.emit_one(sid), redux_mlir)

                # Build PTX and verify redux.sync.add.s32 + 0 C7515 warnings
                with tempfile.TemporaryDirectory() as tmp_redux, tempfile.TemporaryDirectory() as tmp_shfl:
                    rec_redux = s_redux.build(tmp_redux)
                    ptx_redux, stderr_redux = _compile_ptx_and_check(
                        rec_redux.manifest_path, sid, target=profile, mlir_bytes=redux_mlir
                    )
                    self.assertIn("redux.sync.add.s32", ptx_redux)
                    self.assertNotIn("shfl.sync.bfly", ptx_redux)
                    self.assertNotIn("C7515", stderr_redux)
                    self.assertEqual(stderr_redux.strip(), "")

                    # Live A100 GPU execution matching exact reference bit-for-bit
                    if profile == "a100@v0" and _has_a100_gpu():
                        import torch

                        rec_shfl = s_shfl.build(tmp_shfl)
                        rng = random.Random(20261216)
                        acts_u8 = [rng.randint(0, 255) for _ in range(k)]
                        kp = k // 16
                        packed_words = [
                            bn_suite.pack_codes([rng.randint(1, 3) for _ in range(16)])
                            for _ in range(n * kp)
                        ]
                        scales = [0.03125, 0.25]
                        ref_bytes = bn_suite.reference(acts_u8, packed_words, n, k, scales)
                        ref_u32 = list(struct.unpack(f"<{n}I", ref_bytes))

                        t_act = torch.tensor(
                            [a if a < 128 else a - 256 for a in acts_u8],
                            dtype=torch.int8,
                            device="cuda",
                        )
                        t_w = torch.tensor(
                            [w if w < 2**31 else w - 2**32 for w in packed_words],
                            dtype=torch.int32,
                            device="cuda",
                        )
                        t_s = torch.tensor(scales, dtype=torch.float32, device="cuda")
                        t_out_redux = torch.zeros(n, dtype=torch.float32, device="cuda")
                        t_out_shfl = torch.zeros(n, dtype=torch.float32, device="cuda")
                        groups = n // 16

                        for manifest_path, out_buf in (
                            (rec_redux.manifest_path, t_out_redux),
                            (rec_shfl.manifest_path, t_out_shfl),
                        ):
                            pipe = CompiledPipeline.from_build(manifest_path)
                            try:
                                pipe.launch(
                                    buffers={0: t_act, 1: t_w, 2: t_s, 3: out_buf},
                                    scalars={4: groups},
                                )
                                torch.cuda.synchronize()
                            finally:
                                pipe.close()

                        got_redux_u32 = t_out_redux.view(torch.int32).cpu().tolist()
                        got_redux_u32 = [v & 0xFFFFFFFF for v in got_redux_u32]
                        got_shfl_u32 = [v & 0xFFFFFFFF for v in t_out_shfl.view(torch.int32).cpu().tolist()]
                        self.assertEqual(got_redux_u32, ref_u32, "redux.sync GPU output != CPU reference")
                        self.assertEqual(got_redux_u32, got_shfl_u32, "redux.sync GPU output != shfl.sync.bfly")

    def test_scalar_approx_exp_end_to_end_a100(self) -> None:
        exe = _core_exe()
        n = 128
        mlir = f"""\
module {{
  func.func @exp_approx_f32(%x: memref<{n}xf32>, %y: memref<{n}xf32>) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %cN = arith.constant {n} : index
    scf.for %i = %c0 to %cN step %c1 {{
      %v = memref.load %x[%i] : memref<{n}xf32>
      %e = math.exp %v {{kcert.arithmetic = "fp32-exp-approx/v1"}} : f32
      memref.store %e, %y[%i] : memref<{n}xf32>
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
        s = Session(
            mlir,
            contract,
            target="a100@v0",
            device="test-a100@v0",
            allowed_policies=("exact", "fp32-exp-approx/v1"),
            executable=exe,
        )
        lowered = s.lower("exp_approx_f32", "loop.parallelize", at="main", grid=2, block=64)
        self.assertEqual(lowered.stages()[0].state, "lowered")

        replayed = Session.replay(
            mlir,
            contract,
            lowered.recipe(),
            device="test-a100@v0",
            executable=exe,
        )
        self.assertEqual(replayed.candidate_identity, lowered.candidate_identity)

        with tempfile.TemporaryDirectory() as tmp:
            receipt = lowered.build(tmp)
            ptx_text, stderr = _compile_ptx_and_check(receipt.manifest_path, "exp_approx_f32", target="a100@v0")
            self.assertIn("fma.rn.f32", ptx_text)
            self.assertNotIn("C7515", stderr)
            self.assertEqual(stderr.strip(), "")

            if _has_a100_gpu():
                import torch

                xs = [-10.0 + 20.0 * (i / (n - 1)) for i in range(n)]
                t_x = torch.tensor(xs, dtype=torch.float32, device="cuda")
                t_y = torch.empty(n, dtype=torch.float32, device="cuda")
                pipe = CompiledPipeline.from_build(receipt.manifest_path)
                try:
                    pipe.launch(buffers={0: t_x, 1: t_y})
                    torch.cuda.synchronize()
                finally:
                    pipe.close()

                got = t_y.cpu().tolist()
                for xv, gv in zip(xs, got):
                    ref = math.exp(xv)
                    rel = abs(gv - ref) / max(abs(ref), 1e-30)
                    self.assertLess(rel, 1e-4, f"exp({xv})={gv} vs ref={ref} (rel={rel})")


if __name__ == "__main__":
    unittest.main()
