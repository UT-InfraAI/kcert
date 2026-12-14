"""Focused regression tests for materialized 4096x4096 quantization schedules (#1749)."""
from __future__ import annotations

import ast
import importlib.util
import json
import os
import unittest
from pathlib import Path

from kcert import Session

ROOT = Path(__file__).resolve().parents[2]
EXE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core")).resolve()
if not EXE.is_file():
    EXE = (ROOT / "outputs/public/source_core").resolve()


def _pipeline_lower_calls(pipeline_path: Path) -> list[tuple[str, list[int] | None]]:
    tree = ast.parse(pipeline_path.read_text(encoding="utf-8"))
    calls: list[tuple[str, list[int] | None]] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and node.func.attr == "lower":
            pass_name = ast.literal_eval(node.args[1])
            ints = None
            for kw in node.keywords:
                if kw.arg == "integers":
                    ints = ast.literal_eval(kw.value)
            calls.append((pass_name, ints))
    return calls


def _run_pipeline(kdir: Path) -> Session:
    spec = importlib.util.spec_from_file_location("kcert_quant_pipeline", kdir / "pipeline.py")
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.run(executable=EXE)


class Quant4096SchedulesTest(unittest.TestCase):
    def test_materialized_recipes_use_distributed_or_tiled_schedules(self):
        expected_passes = {
            "awq_gemv": [
                "parallel-half-dot-fp16",
                "gpu.coalesce_workgroups",
                "loop.unroll_hint",
                "gpu.coarsen_participants",
                "loop.fuse_current_readonly_flat_members",
                "integer.pack_int4_decode",
                "loop.tile_ordered",
                "loop.unroll_hint",
                "gpu.coalesce_workgroups",
            ],
            "torque_awq": [
                "loop.distribute_carries",
                "gpu.coalesce_workgroups",
                "gpu.coarsen_participants",
                "loop.fuse_current_readonly_members",
                "integer.pack_int4_fp32",
                "memory.fp16.vector_load",
            ],
            "torque_gptq": [
                "integer.pack_int4_fp32",
                "loop.unroll_hint",
                "loop.map_output_folds_tiled",
                "loop.map_output_folds_tiled",
            ],
            "torque_nf4": [
                "loop.distribute_carries",
                "loop.unroll_hint",
                "gpu.coalesce_workgroups",
                "gpu.coarsen_participants",
                "loop.fuse_current_readonly_members",
                "memory.constant_lookup",
            ],
        }
        for problem, passes in expected_passes.items():
            for target in ("a100", "h100"):
                kdir = ROOT / "bench/quant" / problem / "kcert" / target / "full_4096x4096"
                for fname in ("source.mlir", "contract.json", "pipeline.py"):
                    self.assertTrue((kdir / fname).is_file(), f"Missing {kdir / fname}")
                actual = [name for name, _ in _pipeline_lower_calls(kdir / "pipeline.py")]
                self.assertEqual(actual, passes, f"Unexpected passes in {kdir}")

        # Verify GPTQ launch dimensions are properly parallelized (not 1-tile serial).
        for target in ("a100", "h100"):
            calls = _pipeline_lower_calls(
                ROOT / "bench/quant/torque_gptq/kcert" / target / "full_4096x4096/pipeline.py"
            )
            tiled_ints = [ints for name, ints in calls if name == "loop.map_output_folds_tiled"]
            self.assertEqual(tiled_ints[0], [32, 32, 128])
            self.assertEqual(tiled_ints[1], [1, 256, 16])

    def test_replay_materialized_gptq_and_awq_gemv(self):
        if not EXE.is_file():
            self.skipTest("native source_core not built")
        for problem in ("torque_gptq", "awq_gemv"):
            kdir = ROOT / "bench/quant" / problem / "kcert/a100/full_4096x4096"
            mlir = (kdir / "source.mlir").read_text(encoding="utf-8")
            contract = json.loads((kdir / "contract.json").read_text(encoding="utf-8"))
            recipe = _run_pipeline(kdir).recipe()
            replayed = Session.replay(mlir, contract, recipe, device="test-replay", executable=EXE)
            self.assertTrue(all(st.state == "lowered" for st in replayed.stages()))
            self.assertIn("gpu.func", replayed.mlir())


if __name__ == "__main__":
    unittest.main()
