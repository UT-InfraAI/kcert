"""Tests for arbitrary-slice Split-K (K > 16384) and irregular-shape TF32 MMA/WGMMA (#1747)."""
from __future__ import annotations

import importlib.util
import json
import os
from pathlib import Path
import unittest

from bench.kernelbench.l1.gemm.tf32_mma_gemm.splitk_workload import (
    Tf32SplitK,
    choose_split_k_slices,
    reduce_plan,
)
from bench.kernelbench.l2.gemm import tf32mma as l2_tf32mma
from kcert import Session

ROOT = Path(__file__).resolve().parents[2]
EXE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core")).resolve()
if not EXE.is_file():
    EXE = (ROOT / "outputs/public/source_core").resolve()

MATERIALIZED_CASES = [
    ("bench/kernelbench/l1/gemm/large_k_matmul/kcert/a100/full_tf32_mma", "mma.sync"),
    ("bench/kernelbench/l1/gemm/large_k_matmul/kcert/h100/full_tf32_mma", "mma.sync"),
    ("bench/kernelbench/l1/gemm/irregular_matmul/kcert/a100/full_tf32_mma", "mma.sync"),
    ("bench/kernelbench/l1/gemm/irregular_matmul/kcert/h100/full_tf32_mma", "mma.sync"),
    ("bench/kernelbench/l1/gemm/transposed_a_matmul/kcert/h100/full_tf32_mma", "mma.sync"),
    ("bench/kernelbench/l1/gemm/transposed_both_matmul/kcert/h100/full_tf32_mma", "mma.sync"),
]


class SplitKIrregularTf32Tests(unittest.TestCase):
    def test_choose_split_k_slices_arbitrary_large_k(self) -> None:
        # L1 #6: 256 x 256 x 524288 -> 4 tiles/slice, min_s=32, target_tiles=512 -> 128 slices (ks=4096)
        s6 = choose_split_k_slices(256, 256, 524288, k_limit=16384, target_tiles=512)
        self.assertEqual(s6, 128)
        self.assertEqual(524288 % s6, 0)
        self.assertLessEqual(524288 // s6, 16384)

        # Even larger K: 256 x 256 x 1048576 -> min_s=64, ks <= 16384
        s_huge = choose_split_k_slices(256, 256, 1048576, k_limit=16384, target_tiles=256)
        self.assertEqual(1048576 % s_huge, 0)
        self.assertLessEqual(1048576 // s_huge, 16384)

        # L2 p55/p56/p59: 128 x 32768 x 32768
        s_l2 = l2_tf32mma.choose_slices(128, 32768, 32768)
        self.assertEqual(32768 % s_l2, 0)
        self.assertLessEqual(32768 // s_l2, 16384)
        self.assertIsNone(l2_tf32mma.served(128, 32768, 32768, slices=s_l2))

        # Small K <= 16384 with large M, N stays single-slice
        self.assertEqual(l2_tf32mma.choose_slices(4096, 4096, 4096), 1)

    def test_tf32_splitk_nn_and_tn_sources(self) -> None:
        sp_nn = Tf32SplitK(256, 256, 524288, slices=128, b_transposed=False)
        self.assertEqual(sp_nn.ks, 4096)
        self.assertEqual(sp_nn.rows, 128 * 256)
        self.assertEqual(sp_nn.b_index(256, 3, 7), 4096 * 256 + 3 * 256 + 7)
        src_nn = sp_nn.source().decode()
        self.assertIn("%sb = arith.constant 1048576 : index", src_nn)
        self.assertNotIn("%pb =", src_nn)
        self.assertIn("split_reduce", sp_nn.reduce_source().decode())
        self.assertEqual(sp_nn.premised_contract()["schema"], "kcert.source-contract/v2")
        self.assertEqual(len(reduce_plan(256, 256, 128)), 3)

        sp_tn = Tf32SplitK(256, 256, 65536, slices=8, b_transposed=True)
        self.assertEqual(sp_tn.b_index(256, 3, 7), 8192 + 7 * 65536 + 3)
        src_tn = sp_tn.source().decode()
        self.assertIn("%pb = arith.constant 65536 : index", src_tn)

    @unittest.skipUnless(EXE.is_file(), "requires the public extracted compiler")
    def test_materialized_replay_and_tensor_core_emission(self) -> None:
        for rel_dir, expected_insn in MATERIALIZED_CASES:
            with self.subTest(rel_dir=rel_dir):
                d = ROOT / rel_dir
                mlir = (d / "source.mlir").read_text(encoding="utf-8")
                contract = json.loads((d / "contract.json").read_text(encoding="utf-8"))
                spec = importlib.util.spec_from_file_location("kcert_splitk_pipeline", d / "pipeline.py")
                assert spec is not None and spec.loader is not None
                mod = importlib.util.module_from_spec(spec)
                spec.loader.exec_module(mod)
                recipe = mod.run(executable=EXE).recipe()

                replayed = Session.replay(mlir, contract, recipe, device="kcert-test", executable=EXE)
                opt_mlir = replayed.mlir()
                self.assertTrue(all(st.state == "lowered" for st in replayed.stages()))
                self.assertIn(expected_insn, opt_mlir)


if __name__ == "__main__":
    unittest.main()
