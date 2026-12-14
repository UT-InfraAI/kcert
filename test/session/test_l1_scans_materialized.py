"""Regression tests for materialized L1 #89-#93 scan pipelines (`loop.stage_row_scans`)."""
from __future__ import annotations

import importlib.util
import json
import os
from pathlib import Path
import tempfile
import unittest

from kcert import Session

ROOT = Path(__file__).resolve().parents[2]
EXE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core")).resolve()
if not EXE.is_file():
    EXE = (ROOT / "outputs/public/source_core").resolve()

SCAN_ENTRIES = [
    ("bench/kernelbench/l1/pool_reduce/cumsum/kcert/a100/full", "a100@v0", [8, 2]),
    ("bench/kernelbench/l1/pool_reduce/cumsum/kcert/h100/full", "h100@v0", [16, 2]),
    ("bench/kernelbench/l1/pool_reduce/scans/kcert/a100/cumprod_full", "a100@v0", [8, 2]),
    ("bench/kernelbench/l1/pool_reduce/scans/kcert/h100/cumprod_full", "h100@v0", [16, 2]),
    ("bench/kernelbench/l1/pool_reduce/scans/kcert/a100/reverse_full", "a100@v0", [8, 2]),
    ("bench/kernelbench/l1/pool_reduce/scans/kcert/h100/reverse_full", "h100@v0", [16, 2]),
    ("bench/kernelbench/l1/pool_reduce/scans/kcert/a100/exclusive_full", "a100@v0", [8, 2]),
    ("bench/kernelbench/l1/pool_reduce/scans/kcert/h100/exclusive_full", "h100@v0", [16, 2]),
    ("bench/kernelbench/l1/pool_reduce/scans/kcert/a100/masked_full", "a100@v0", [8, 4]),
    ("bench/kernelbench/l1/pool_reduce/scans/kcert/h100/masked_full", "h100@v0", [16, 4]),
]


def _run_pipeline(entry: Path) -> Session:
    spec = importlib.util.spec_from_file_location("kcert_scan_pipeline", entry / "pipeline.py")
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.run(executable=EXE)


@unittest.skipUnless(EXE.is_file(), "requires the public extracted compiler")
class L1ScansMaterializedTests(unittest.TestCase):
    def test_l1_scan_materialized_lowered_and_builds(self) -> None:
        for rel_dir, target, expected_ints in SCAN_ENTRIES:
            with self.subTest(rel_dir=rel_dir, target=target):
                entry = ROOT / rel_dir
                built = _run_pipeline(entry)
                recipe = built.recipe()
                self.assertEqual(recipe["target"], target)
                self.assertEqual(len(recipe["steps"]), 1)
                step = recipe["steps"][0]
                self.assertEqual(step["pass"], "loop.stage_row_scans")
                self.assertEqual(step["sites"], [4])
                self.assertEqual(step["params"]["integers"], expected_ints)

                contract = json.loads((entry / "contract.json").read_text(encoding="utf-8"))
                session = Session.replay(entry / "source.mlir", contract, recipe, executable=EXE)
                stages = session.stages()
                self.assertEqual(len(stages), 1)
                self.assertEqual(stages[0].state, "lowered")

                # Must build cleanly without allow_serial=True (regression for #1748).
                with tempfile.TemporaryDirectory() as tmp:
                    receipt = session.build(Path(tmp) / "build")
                    self.assertEqual(len(receipt.stages), 1)
                    self.assertTrue(receipt.manifest_path.exists())


if __name__ == "__main__":
    unittest.main()
