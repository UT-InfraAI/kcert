"""Focused tests for L2 Hopper WGMMA (#29/#37/#81/#88/#94/#95) and L1 pooling/depthwise/loss schedules."""
from __future__ import annotations

import importlib.util
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
EXE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core"))
if not EXE.is_file():
    EXE = ROOT / "outputs/public/source_core"


def _load_pipeline_module(path: Path):
    spec = importlib.util.spec_from_file_location(path.stem, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class TestL2WgmmaAndL1Schedules(unittest.TestCase):
    @unittest.skipUnless(EXE.exists(), "requires built kcert_cli.exe")
    def test_l2_activation_and_groupnorm_wgmma_emit_wgmma(self):
        targets = [
            ("l2_activation_gemm", "p29_wgmma"),
            ("l2_activation_gemm", "p81_wgmma"),
            ("l2_activation_gemm", "p95_wgmma"),
            ("l2_gemm_groupnorm", "p37_wgmma"),
            ("l2_gemm_groupnorm", "p88_wgmma"),
            ("l2_gemm_groupnorm", "p94_wgmma"),
        ]
        for folder, cfg in targets:
            with self.subTest(folder=folder, cfg=cfg):
                pdir = ROOT / "bench/kernelbench/l2" / folder / "kcert/h100" / cfg
                self.assertTrue((pdir / "pipeline.py").exists())
                mod = _load_pipeline_module(pdir / "pipeline.py")
                sess = mod.run(executable=EXE)
                self.assertTrue(all(st.state == "lowered" for st in sess.stages()))
                opt = sess.mlir()
                self.assertIn("wgmma.mma_async", opt)
                self.assertNotIn("vote.sync", opt)

    @unittest.skipUnless(EXE.exists(), "requires built kcert_cli.exe")
    def test_l1_pooling_depthwise_loss_schedules(self):
        entries = [
            ("pool_reduce/avg_pool1d", "full", ("loop.map_output_folds_tiled", "index.narrow_readonly", "loop.unroll_hint")),
            ("pool_reduce/max_pool2d", "full", ("loop.map_output_folds_tiled", "floating.ordered_max", "index.narrow_readonly")),
            ("pool_reduce/max_pool3d", "full", ("loop.map_output_folds_tiled", "floating.ordered_max", "index.narrow_readonly")),
            ("pool_reduce/avg_pool3d", "full", ("loop.map_output_folds_tiled", "loop.unroll_hint")),
            ("conv/depthwise_conv2d", "full", ("loop.map_output_folds_tiled", "index.narrow_readonly", "loop.unroll_hint")),
            ("conv/depthwise_conv2d_variants", "83_full", ("loop.map_output_folds_tiled", "index.narrow_readonly", "loop.unroll_hint")),
            ("conv/depthwise_conv2d_variants", "84_full", ("loop.map_output_folds_tiled", "index.narrow_readonly", "loop.unroll_hint")),
            ("conv/depthwise_conv2d_variants", "85_full", ("loop.map_output_folds_tiled", "index.narrow_readonly", "loop.unroll_hint")),
            ("pool_reduce/hinge_loss", "full", ("loop.map_output_folds_tiled", "index.narrow_readonly", "loop.unroll_hint")),
            ("pool_reduce/huber_loss", "full", ("loop.map_output_folds_tiled", "index.narrow_readonly", "loop.unroll_hint")),
            ("pool_reduce/kl_div", "full", ("loop.map_output_folds_tiled", "index.narrow_readonly", "loop.unroll_hint")),
        ]
        for rel, cfg, markers in entries:
            for tkey in ("a100", "h100"):
                with self.subTest(rel=rel, cfg=cfg, target=tkey):
                    pdir = ROOT / "bench/kernelbench/l1" / rel / "kcert" / tkey / cfg
                    text = (pdir / "pipeline.py").read_text(encoding="utf-8")
                    for m in markers:
                        self.assertIn(m, text)
                    mod = _load_pipeline_module(pdir / "pipeline.py")
                    sess = mod.run(executable=EXE)
                    self.assertTrue(all(st.state == "lowered" for st in sess.stages()))


if __name__ == "__main__":
    unittest.main()
