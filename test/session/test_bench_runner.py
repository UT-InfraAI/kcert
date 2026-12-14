"""Tests for the unified Session-based benchmark runner (`bench/common/runner.py`)."""
from __future__ import annotations

import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.common import runner as bench_runner
from bench.common.runner import run_program
from bench.export.l1 import export_l1_kernel
from bench.export.l2 import export_l2_gemm_problem
from bench.export.quant import export_quant_problem
from kcert import Rejected, Session
from kcert.session import VERIFIED_ASSURANCE
from kcert.launch import CompiledPipeline, LaunchPlan, PublicParamSpec, StageLaunchPlan, BoundArgument
from runtime.backend import mlir_nvvm

EXE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core")).resolve()
if not EXE.is_file():
    EXE = (ROOT / "outputs/public/source_core").resolve()


class BenchRunnerTests(unittest.TestCase):
    def test_runner_imports_zero_runtime_compiler_modules(self):
        script = (
            "import sys\n"
            "import bench.common.runner\n"
            "bad = [m for m in sys.modules if m == 'runtime.compiler' or m.startswith('runtime.compiler.')]\n"
            "assert not bad, f'runner loaded legacy runtime.compiler modules: {bad}'\n"
        )
        res = subprocess.run([sys.executable, "-c", script], cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(res.returncode, 0, msg=res.stderr or res.stdout)

    def test_compile_and_replay_exported_l1_l2_quant(self):
        # 1. L1 kernel
        l1_src = ROOT / "bench/kernelbench/l1/gemm/square_matmul/source.mlir"
        l1_ct = ROOT / "bench/kernelbench/l1/gemm/square_matmul/contract.json"
        if l1_src.is_file() and l1_ct.is_file():
            l1_prog = export_l1_kernel(l1_src, l1_ct, name="l1_square_matmul")
        else:
            l1_prog = export_l1_kernel(
                ROOT / "bench/micro/compiler_m2/increment/source.mlir",
                ROOT / "bench/micro/compiler_m2/increment/contract.json",
                name="m2_increment",
            )
        r_l1 = run_program(l1_prog, target="a100@v0", mode="replay", executable=EXE)
        self.assertTrue(r_l1.replay_verified)
        self.assertEqual(r_l1.stage_count, 1)
        self.assertEqual(r_l1.mode, "replay")

        # 2. L2 chain (problem 9: GEMM + epilogue)
        l2_prog = export_l2_gemm_problem(9, dims=(16, 32, 8))
        r_l2 = run_program(
            l2_prog,
            target="a100@v0",
            mode="replay",
            schedule=lambda s: s.lower("epilogue", "loop.parallelize", grid=1, block=128),
            executable=EXE,
        )
        self.assertTrue(r_l2.replay_verified)
        self.assertEqual(r_l2.stage_count, 2)
        self.assertEqual(r_l2.recipe_steps, 1)

        # 3. Quant problem (awq_dequantize f16)
        q_prog = export_quant_problem("awq_dequantize", variant="f16")
        r_q = run_program(q_prog, target="a100@v0", mode="compile", executable=EXE)
        self.assertFalse(r_q.replay_verified)
        self.assertEqual(r_q.stage_count, 1)
        self.assertTrue(r_q.program_digest)

    def test_kcert_marker_and_arithmetic_regexes(self):
        description = {
            "entry_point": "k",
            "argument_abi": ["pointer"],
            "grid_dim": [1, 1, 1],
            "block_dim": [128, 1, 1],
            "dynamic_smem_bytes": 0,
            "target": "h100@v0",
            "numerical_contract": {},
            "numerical_evidence": {},
        }
        emission = (
            b"module {\n"
            b"  // kcert.dynamic_smem_bytes = 6144\n"
            b"  %arena = gpu.dynamic_shared_memory : memref<?xi8, #gpu.address_space<workgroup>>\n"
            b"}\n"
        )
        binding = mlir_nvvm.source_launch_binding(description, emission)
        self.assertEqual(binding["dynamic_smem_bytes"], 6144)
        self.assertTrue(binding["smem_optin"])

        legacy_emission = (
            b"module {\n"
            b"  // kdsl.dynamic_smem_bytes = 6144\n"
            b"  %arena = gpu.dynamic_shared_memory : memref<?xi8, #gpu.address_space<workgroup>>\n"
            b"}\n"
        )
        with self.assertRaises(ValueError):
            mlir_nvvm.source_launch_binding(description, legacy_emission)

        l3_dir = str(ROOT / "bench/kernelbench/l3")
        added_path = l3_dir not in sys.path
        if added_path:
            sys.path.insert(0, l3_dir)
        try:
            from bench.kernelbench.l3.fusion_inline import _ARITHMETIC
        finally:
            if added_path and l3_dir in sys.path:
                sys.path.remove(l3_dir)

        op = '    %y = math.exp %x {kcert.arithmetic = "fp32-exp-approx/v1"} : f32\n'
        self.assertNotIn("{", _ARITHMETIC.sub("", op))
        self.assertNotIn("}", _ARITHMETIC.sub("", op))

    def test_build_preserves_tf32_mlp_dynamic_shared_memory(self):
        schedule_path = ROOT / "bench/kernelbench/l3/kcert/a100/model_01_tf32_seg0/pipeline.py"
        run = runpy.run_path(str(schedule_path))["run"]
        session = run(executable=EXE)
        with tempfile.TemporaryDirectory() as directory:
            destination = Path(directory)
            cache = destination / "cache"
            for name in ("fresh", "cached"):
                receipt = session.build(destination / name, cache_dir=cache)
                pipeline = CompiledPipeline.from_build(receipt.manifest_path, compile_cubins=False)
                shared = {stage.stage_id: stage.dynamic_smem for stage in pipeline.plan.stages}
                self.assertEqual(shared, {
                    "s0_addmm_0": 132128,
                    "s0_addmm_1": 0,
                    "s2_addmm_0": 132128,
                    "s2_addmm_1": 0,
                    "s4_addmm_0": 132128,
                    "s4_addmm_1": 0,
                })

    def test_bench_mode_requires_inputs_and_temp_build_returns_no_stale_cubins(self):
        src = ROOT / "bench/micro/compiler_m2/increment/source.mlir"
        ct = ROOT / "bench/micro/compiler_m2/increment/contract.json"
        with self.assertRaisesRegex(ValueError, "requires `inputs`"):
            run_program(src, ct, target="a100@v0", mode="bench", executable=EXE)

        with self.assertRaises(SystemExit) as ctx:
            bench_runner.main(["--mlir", str(src), "--contract", str(ct), "--mode", "bench"])
        self.assertNotEqual(ctx.exception.code, 0)

        # Mock CompiledPipeline.from_build to avoid requiring ptxas on CPU-only hosts
        with tempfile.TemporaryDirectory() as fake_dir:
            fake_cubin = Path(fake_dir) / "increment.cubin"
            fake_cubin.write_bytes(b"\x7fELFcubin")
            fake_pipeline = CompiledPipeline(
                LaunchPlan(
                    build_dir=Path(fake_dir),
                    manifest_path=Path(fake_dir) / "manifest.json",
                    target="a100@v0",
                    problem_identity="p",
                    candidate_identity="c",
                    public_params=(),
                    internal_buffers=(),
                    stages=(),
                    total_internal_bytes=0,
                ),
                cubins={"increment": fake_cubin},
            )
            with patch.object(bench_runner.CompiledPipeline, "from_build", return_value=fake_pipeline):
                res_tmp = run_program(src, ct, target="a100@v0", mode="build", executable=EXE)
                self.assertEqual(res_tmp.cubin_paths, ())
                self.assertNotIn("manifest_path", res_tmp.extra)
                self.assertEqual(res_tmp.extra["cubin_count"], 1)
                self.assertEqual(res_tmp.extra["cubin_bytes"], 9)

            persist_dir = Path(fake_dir) / "persist"
            with patch.object(bench_runner.CompiledPipeline, "from_build", return_value=fake_pipeline):
                res_dir = run_program(src, ct, target="a100@v0", mode="build", build_dir=persist_dir, executable=EXE)
                self.assertEqual(res_dir.cubin_paths, (str(fake_cubin),))
                self.assertIn("manifest_path", res_dir.extra)
                # Each built stage records the label of the printer that produced it (#1704).
                manifest = json.loads(Path(res_dir.extra["manifest_path"]).read_text())
                self.assertEqual(res_dir.extra["emission_assurance"],
                                 {rec["id"]: rec["emission_assurance"] for rec in manifest["stages"]})
                self.assertTrue(all("label" in label for label in res_dir.extra["emission_assurance"].values()))
                # Every emission accepted by Session is in VERIFIED_ASSURANCE.
                labels = {label["label"] for label in res_dir.extra["emission_assurance"].values()}
                self.assertTrue(labels <= VERIFIED_ASSURANCE)

    def test_prepared_launch_never_rereads_manifest(self):
        stage = StageLaunchPlan(
            stage_id="s0",
            symbol="s0",
            kind="stage_launch",
            state="lowered",
            policy="exact",
            stage_identity="id",
            artifact_path=Path("/nonexistent/s0.mlir"),
            grid=(1, 1, 1),
            block=(32, 1, 1),
            dynamic_smem=0,
            argument_abi=("pointer", "index64", "index64"),
            bound_arguments=(
                BoundArgument(abi="pointer", kind="public_buffer", value=None, name="x", param=0, offset_bytes=16),
                BoundArgument(abi="index64", kind="scalar", value=None, name="n", param=1),
                BoundArgument(abi="index64", kind="scaled", value=None, name="n", param=1, stride=4),
            ),
        )
        plan = LaunchPlan(
            build_dir=Path("/nonexistent"),
            manifest_path=Path("/nonexistent/manifest.json"),
            target="a100@v0",
            problem_identity="p",
            candidate_identity="c",
            public_params=(
                PublicParamSpec(param=0, kind="memref", name="x", elem="f32", extent=8),
                PublicParamSpec(param=1, kind="index", name="n"),
            ),
            internal_buffers=(),
            stages=(stage,),
            total_internal_bytes=0,
        )
        pipeline = CompiledPipeline(plan)
        pipeline._loaded = True
        pipeline._functions = {"s0": 0x1234}

        class _FakeCuda:
            def __init__(self):
                self.launches = 0

            def cuLaunchKernel(self, *args):
                self.launches += 1
                return 0

        fake_cuda = _FakeCuda()
        with patch.object(pipeline, "_require_cuda", return_value=(fake_cuda, lambda code, msg="": None, None)), \
             patch("kcert.launch.prepare_launch_plan", side_effect=AssertionError("must not re-read manifest")):
            prepared = pipeline.prepare({"x": 0x1000}, {"n": 5})
            prepared.launch()
            prepared.launch()
            pipeline.launch({"x": 0x1000}, {"n": 6})
        self.assertEqual(fake_cuda.launches, 3)
        bound = pipeline._bind_stage_arguments(stage, buffers={"x": 0x1000}, scalars={"n": 5})
        self.assertEqual(bound[0].value, 0x1010)
        self.assertEqual(bound[1].value, 5)
        self.assertEqual(bound[2].value, 20)


if __name__ == "__main__":
    unittest.main()
