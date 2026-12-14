"""Unit tests for the 7 materialized L1 ConvTranspose tasks (#64, #72, #74, #75, #77, #79, #81)."""
from __future__ import annotations

import importlib.util
import json
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.kernelbench.l1.conv.conv_transpose_common import livephase, workload as ctc_wl

CONV_ROOT = ROOT / "bench" / "kernelbench" / "l1" / "conv"
EXE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core"))

TF32_MMA_IDS = (64, 74, 77, 79, 81)
ORDERED_FP32_IDS = (72, 75)
ALL_SEVEN_IDS = (64, 72, 74, 75, 77, 79, 81)
TARGETS = ("a100", "h100")


class L1ConvTransposeMaterializedTests(unittest.TestCase):
    def test_no_scalar_fallback(self) -> None:
        for pid in ALL_SEVEN_IDS:
            for target in TARGETS:
                with self.subTest(pid=pid, target=target):
                    cfg = CONV_ROOT / f"conv_transpose_{pid}" / "kcert" / target / "full"
                    pipe_py = (cfg / "pipeline.py").read_text(encoding="utf-8")
                    self.assertNotIn("loop.map_output_folds", pipe_py)
                    self.assertTrue((cfg / "source.mlir").is_file())
                    self.assertTrue((cfg / "contract.json").is_file())
                    self.assertIn(f"TARGET = '{target}@v0'", pipe_py)

    def test_tf32_mma_emitted_with_premises(self) -> None:
        for pid in TF32_MMA_IDS:
            for target in TARGETS:
                with self.subTest(pid=pid, target=target):
                    cfg = CONV_ROOT / f"conv_transpose_{pid}" / "kcert" / target / "full"
                    pipe_py = (cfg / "pipeline.py").read_text(encoding="utf-8")
                    self.assertIn("contraction.tf32_mma", pipe_py)
                    contract = json.loads((cfg / "contract.json").read_text(encoding="utf-8"))
                    values = contract.get("values", [])
                    self.assertEqual(len(values), 4)
                    kinds = {(v["argument"], v["kind"]) for v in values}
                    weight_arg = 2 if pid == 77 else 1  # #77 reads prelaid (arg 2) in stage 1
                    self.assertEqual(kinds, {
                        (0, "finite-magnitude"),
                        (weight_arg, "finite-magnitude"),
                        (0, "no-subnormal"),
                        (weight_arg, "no-subnormal"),
                    })
                    if EXE.is_file():
                        spec = importlib.util.spec_from_file_location(f"kcert_ct_{pid}_{target}", cfg / "pipeline.py")
                        assert spec is not None and spec.loader is not None
                        mod = importlib.util.module_from_spec(spec)
                        spec.loader.exec_module(mod)
                        opt = mod.run(executable=EXE).mlir()
                        self.assertIn("mma.sync", opt, f"conv_transpose_{pid} ({target}) missing mma.sync")

    def test_grouped_ordered_fp32_conv(self) -> None:
        for pid in ORDERED_FP32_IDS:
            for target in TARGETS:
                with self.subTest(pid=pid, target=target):
                    cfg = CONV_ROOT / f"conv_transpose_{pid}" / "kcert" / target / "full"
                    pipe_py = (cfg / "pipeline.py").read_text(encoding="utf-8")
                    self.assertIn("contraction.ordered_fp32_conv", pipe_py)
                    contract = json.loads((cfg / "contract.json").read_text(encoding="utf-8"))
                    self.assertEqual(contract.get("values", []), [])

    def test_livephase_spec_for_77(self) -> None:
        g77 = ctc_wl.ConvTranspose.original(77)
        sp = livephase.pipeline_spec(g77, conv_grid=216)
        self.assertEqual([st.name for st in sp.stages], ["weight", "conv", "interleave"])
        self.assertEqual(sp.stages[1].policy, "a100-tf32-mma/v1")
        self.assertEqual(sp.full, {"rows": g77.rows, "count": g77.outputs})

    def test_livephase_rejects_ineligible_geometries(self) -> None:
        with self.assertRaises(ValueError):
            livephase.LivePhase(ctc_wl.ConvTranspose.original(81))  # dilation 2 not divisible by stride 5
        with self.assertRaises(ValueError):
            livephase.LivePhase(ctc_wl.ConvTranspose.original(72))  # groups = 4


if __name__ == "__main__":
    unittest.main()
