"""Regression tests for pack_phase_weights pipeline.py rendering and upgraded L1 schedules."""
from __future__ import annotations

import importlib.util
import json
from pathlib import Path
import unittest

from bench.export.materialize import render_pipeline_py
from kcert import Session

ROOT = Path(__file__).resolve().parents[2]
EXE = ROOT / "outputs/public-native/source_core"


def _load_and_run_pipeline(path: Path):
    spec = importlib.util.spec_from_file_location("kcert_test_pipeline", path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.run(executable=EXE)


class TestPackPhaseWeightsAndL1Upgrades(unittest.TestCase):
    def test_render_pipeline_py_filters_pack_phase_weights_metadata(self) -> None:
        recipe = {
            "allowed_policies": ["exact", "a100-tf32-mma/v1"],
            "steps": [
                {
                    "op": "expand",
                    "stage": "conv",
                    "via": "pack_phase_weights",
                    "names": ["conv_pack_weights", "conv_packed"],
                    "policy": "exact",
                    "params": {"ic": 32, "oc": 64, "taps": 27, "words": 55296},
                },
            ],
        }
        rendered = render_pipeline_py("l2_test", "a100@v0", "full", recipe)
        self.assertIn(
            "session = session.expand('conv', via='pack_phase_weights', names=['conv_pack_weights', 'conv_packed'])",
            rendered,
        )
        for bad in ("ic=", "oc=", "taps=", "words="):
            self.assertNotIn(bad, rendered)

    @unittest.skipUnless(EXE.is_file(), "native source_core executable not built")
    def test_l2_pack_phase_weights_pipelines_replay(self) -> None:
        paths = [
            ROOT / "bench/kernelbench/l2/l2_49/kcert/a100/full/pipeline.py",
            ROOT / "bench/kernelbench/l2/l2_49/kcert/h100/full/pipeline.py",
            ROOT / "bench/kernelbench/l2/l2_layernorm_transposed/kcert/a100/p3/pipeline.py",
            ROOT / "bench/kernelbench/l2/l2_layernorm_transposed/kcert/a100/p34/pipeline.py",
            ROOT / "bench/kernelbench/l2/l2_layernorm_transposed/kcert/h100/p3/pipeline.py",
            ROOT / "bench/kernelbench/l2/l2_tconv/kcert/a100/p20/pipeline.py",
            ROOT / "bench/kernelbench/l2/l2_tconv/kcert/a100/p26/pipeline.py",
        ]
        for p in paths:
            with self.subTest(path=str(p.relative_to(ROOT))):
                sess = _load_and_run_pipeline(p)
                self.assertTrue(all(st.state == "lowered" for st in sess.stages()))
                replayed = Session.replay(
                    (p.parent / "source.mlir").read_text(encoding="utf-8"),
                    json.loads((p.parent / "contract.json").read_text(encoding="utf-8")),
                    sess.recipe(),
                    executable=EXE,
                )
                self.assertEqual(sess.mlir(), replayed.mlir())

    @unittest.skipUnless(EXE.is_file(), "native source_core executable not built")
    def test_upgraded_l1_pipelines_lowered_and_replay(self) -> None:
        cases = [
            ("bench/kernelbench/l1/conv/pointwise_conv2d", 1, "mma.sync"),
            ("bench/kernelbench/l1/conv/depthwise_separable_conv2d", 2, "mma.sync"),
            ("bench/kernelbench/l1/gemm/matvec", 2, "nvvm.shfl.sync"),
            ("bench/kernelbench/l1/norm/rmsnorm", 1, None),
            ("bench/kernelbench/l1/pool_reduce/triplet_margin_loss", 4, "nvvm.shfl.sync"),
            ("bench/kernelbench/l1/norm/layernorm", 5, None),
            ("bench/kernelbench/l1/norm/softmax", 6, None),
        ]
        for rel, expected_stages, marker in cases:
            for tgt in ("a100", "h100"):
                p = ROOT / rel / "kcert" / tgt / "full" / "pipeline.py"
                with self.subTest(path=str(p.relative_to(ROOT))):
                    self.assertTrue(p.is_file(), f"missing {p}")
                    sess = _load_and_run_pipeline(p)
                    self.assertEqual(len(sess.stages()), expected_stages)
                    self.assertTrue(all(st.state == "lowered" for st in sess.stages()))
                    replayed = Session.replay(
                        (p.parent / "source.mlir").read_text(encoding="utf-8"),
                        json.loads((p.parent / "contract.json").read_text(encoding="utf-8")),
                        sess.recipe(),
                        executable=EXE,
                    )
                    opt = sess.mlir()
                    self.assertEqual(opt, replayed.mlir())
                    if marker is not None:
                        self.assertIn(marker, opt)


if __name__ == "__main__":
    unittest.main()
