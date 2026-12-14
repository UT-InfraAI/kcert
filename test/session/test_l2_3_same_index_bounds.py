"""#1637: same-index fusion on L2_3 (ConvTranspose3d_Sum_LayerNorm_AvgPool_GELU, a100 p3 pipeline).

The nest same-index checker needs the producer row count R and the consumer count N with N = R * P.
- With constant counts (rows = 2048) both conv+bias and pool+gelu fuse, the 2-level row/col producer into the
  flat consumer, including bias's `%sum_weight[0]` scalar load; pool_gelu then takes pool's schedule.
- With the checked-in runtime counts (`%rows`, `%scaled_rows_* = arith.muli %rows, %P`) both fuse through the
  scaled-count check (`program_same_index_fuse_check3`). The certificate states the scaled-slot premise it uses
  (`value_premises`: the slot holds rows * P, rows within its contract bound), and the recipe step records it.
- A scaled count with the wrong stride (N = rows * P' with P' != P) is still refused.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from functools import lru_cache
from bench.export.l2 import export_l2_pipeline  # noqa: E402
from bench.kernelbench.l2.l2_layernorm_transposed import workload as l2_ln_workload  # noqa: E402
from kcert import Rejected, Session  # noqa: E402

EXE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core"))
POLICIES = ("a100-tf32-mma/v1", "exact")


@lru_cache(maxsize=1)
def _unfused_p3():
    return export_l2_pipeline(l2_ln_workload.spec(3), name="l2_p3_unfused")


def _runtime_pipeline() -> str:
    return _unfused_p3().mlir


def _constant_pipeline() -> str:
    """The same pipeline with rows fixed to 2048 and the flat counts to rows * P."""
    text = _runtime_pipeline()
    head = "    %c131072 = arith.constant 131072 : index\n"
    assert text.count(head) >= 1
    text = text.replace(head, head + "    %c2048 = arith.constant 2048 : index\n"
                        "    %c268435456 = arith.constant 268435456 : index\n"
                        "    %c33554432 = arith.constant 33554432 : index\n", 1)
    for old, new in (
        ("@conv_transpose3d(%x, %w, %y, %rows)", "@conv_transpose3d(%x, %w, %y, %c2048)"),
        ("%z, %scaled_rows_131072) {kcert.stage = \"bias\"}", "%z, %c268435456) {kcert.stage = \"bias\"}"),
        ("@pool(%normalized, %pooled, %rows)", "@pool(%normalized, %pooled, %c2048)"),
        ("@gelu(%pooled, %out, %scaled_rows_16384)", "@gelu(%pooled, %out, %c33554432)"),
    ):
        assert text.count(old) == 1, old
        text = text.replace(old, new)
    return text


def _session(text: str) -> Session:
    return Session(text, _unfused_p3().contract, target="a100@v0", allowed_policies=POLICIES, executable=EXE)


@unittest.skipUnless(EXE.exists(), "needs a native source_core (KCERT_SOURCE_CORE)")
class L23SameIndexBoundsTests(unittest.TestCase):
    def test_constant_counts_fuse_conv_bias_and_pool_gelu(self) -> None:
        s0 = _session(_constant_pipeline())
        s1 = s0.fuse(["conv", "bias"], via="same_index", name="conv_bias", mode="drop")
        s2 = s1.fuse(["pool", "gelu"], via="same_index", name="pool_gelu", mode="drop")
        self.assertEqual([st.id for st in s2.stages()], ["conv_bias", "stats", "normalize", "pool_gelu"])
        # The 2-level producer nest survives, with the consumer body in its column loop.
        self.assertEqual(sorted(s2.labels("pool_gelu")), ["col", "k", "row"])
        # pool_gelu takes pool's schedule.
        row = s2.labels("pool_gelu")["row"]
        s3 = s2.lower("pool_gelu", "loop.unroll_hint", at=s2.labels("pool_gelu")["k"], integers=[8])
        s3.lower("pool_gelu", "loop.map_output_folds_tiled", at=row, integers=[2048, 256, 64],
                 strings=["static_launch"])

    def test_runtime_scaled_counts_fuse(self) -> None:
        s0 = _session(_runtime_pipeline())
        for pair, stride in ((["conv", "bias"], 131072), (["pool", "gelu"], 16384)):
            with self.subTest(pair=pair):
                s1 = s0.fuse(pair, via="same_index", name="_".join(pair), mode="drop")
                self.assertIn("_".join(pair), [st.id for st in s1.stages()])
                step = s1.recipe()["steps"][-1]
                self.assertEqual(step["op"], "fuse")
                self.assertEqual(step.get("value_premises"),
                                 [{"kind": "scaled-slot", "slot": step["value_premises"][0]["slot"], "param": 7,
                                   "stride": stride, "upper": 2048}])
        # The L2_3 route: pool+gelu fused, pool's schedule; conv and bias stay separate stages.
        s2 = s0.fuse(["pool", "gelu"], via="same_index", name="pool_gelu", mode="drop")
        self.assertEqual([st.id for st in s2.stages()], ["conv", "bias", "stats", "normalize", "pool_gelu"])
        self.assertEqual(sorted(s2.labels("pool_gelu")), ["col", "k", "row"])
        row = s2.labels("pool_gelu")["row"]
        s3 = s2.lower("pool_gelu", "loop.unroll_hint", at=s2.labels("pool_gelu")["k"], integers=[8])
        s3.lower("pool_gelu", "loop.map_output_folds_tiled", at=row, integers=[2048, 256, 64],
                 strings=["static_launch"])

    def test_constant_counts_record_no_premise(self) -> None:
        s0 = _session(_constant_pipeline())
        s1 = s0.fuse(["pool", "gelu"], via="same_index", name="pool_gelu", mode="drop")
        self.assertNotIn("value_premises", s1.recipe()["steps"][-1])

    def test_mismatched_scale_is_refused(self) -> None:
        """gelu's count rows * 8192 is not pool's rows * 16384: the scaled check must refuse."""
        text = _runtime_pipeline()
        head = "    %scaled_rows_16384 = arith.muli %rows, %c16384 : index\n"
        self.assertEqual(text.count(head), 1)
        text = text.replace(head, head + "    %c8192 = arith.constant 8192 : index\n"
                            "    %scaled_rows_8192 = arith.muli %rows, %c8192 : index\n", 1)
        old = "@gelu(%pooled, %out, %scaled_rows_16384)"
        self.assertEqual(text.count(old), 1)
        text = text.replace(old, "@gelu(%pooled, %out, %scaled_rows_8192)")
        s0 = _session(text)
        with self.assertRaises(Rejected) as ctx:
            s0.fuse(["pool", "gelu"], via="same_index", name="pool_gelu", mode="drop")
        self.assertEqual(ctx.exception.code, "template_refused")
        self.assertEqual((ctx.exception.diagnostic or {}).get("reason"), "same_index_check_refused")


if __name__ == "__main__":
    unittest.main()
