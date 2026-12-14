"""KCert pass schedule for l3_model_06 (a100@v0, model_06_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_archived_conv_grouped_gemm_0', 'loop.parallelize', at=[3], integers=[3600, 256])
    session = session.lower('s0_archived_conv_grouped_gemm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s0_archived_conv_grouped_gemm_2', 'loop.parallelize', at=[4], integers=[65535, 256])
    session = session.lower('s1_archived_conv_grouped_gemm_0', 'loop.parallelize', at=[3], integers=[1800, 256])
    session = session.lower('s1_archived_conv_grouped_gemm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[32, 64, 8, 16, 32, 4, 1])
    session = session.lower('s1_archived_conv_grouped_gemm_2', 'loop.parallelize', at=[4], integers=[65535, 256])
    session = session.lower('s2_archived_conv_winograd_0', 'loop.parallelize', at=[8], integers=[756, 256])
    session = session.lower('s2_archived_conv_winograd_1', 'contraction.ordered_fp32_conv', at=[], integers=[4, 1, 864])
    session = session.lower('s2_archived_conv_winograd_2', 'contraction.ordered_fp32_conv', at=[], integers=[4, 1, 864])
    session = session.lower('s2_archived_conv_winograd_3', 'contraction.ordered_fp32_conv', at=[], integers=[4, 1, 864])
    session = session.lower('s2_archived_conv_winograd_4', 'contraction.ordered_fp32_conv', at=[], integers=[4, 1, 864])
    session = session.lower('s2_archived_conv_winograd_5', 'contraction.ordered_fp32_conv', at=[], integers=[4, 1, 864])
    session = session.lower('s2_archived_conv_winograd_6', 'contraction.ordered_fp32_conv', at=[], integers=[4, 1, 864])
    session = session.lower('s2_archived_conv_winograd_7', 'contraction.ordered_fp32_conv', at=[], integers=[4, 1, 864])
    session = session.lower('s2_archived_conv_winograd_8', 'loop.parallelize', at=[7], integers=[65535, 256])
    session = session.lower('s3_archived_conv_grouped_gemm_0', 'loop.parallelize', at=[3], integers=[300, 256])
    session = session.lower('s3_archived_conv_grouped_gemm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[16, 64, 8, 16, 64, 2, 1])
    session = session.lower('s3_archived_conv_grouped_gemm_2', 'loop.parallelize', at=[4], integers=[31360, 256])
    session = session.lower('s4_archived_conv_direct_0', 'loop.parallelize', at=[10], integers=[16245, 512])
    session = session.lower('s4_archived_conv_direct_1', 'contraction.ordered_fp32_conv', at=[], integers=[16, 64, 8, 16, 64, 2, 1])
    session = session.lower('s4_archived_conv_direct_2', 'loop.parallelize', at=[4], integers=[47040, 512])
    session = session.lower('s5_archived_pool', 'index.narrow_readonly', at=[20, 2, 0], integers=[32])
    session = session.lower('s5_archived_pool', 'floating.ordered_max', at=[20, 2, 0])
    session = session.lower('s5_archived_pool', 'loop.map_output_folds_tiled', at=[20], integers=[2048, 256, 4], strings=['static_launch'])
    session = session.lower('s6_archived_conv_grouped_gemm_0', 'loop.parallelize', at=[3], integers=[1200, 256])
    session = session.lower('s6_archived_conv_grouped_gemm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s6_archived_conv_grouped_gemm_2', 'loop.parallelize', at=[4], integers=[65535, 256])
    session = session.lower('s7_archived_cat_0', 'loop.parallelize', at=[2], integers=[18816, 512])
    session = session.lower('s7_archived_cat_1', 'loop.parallelize', at=[2], integers=[18816, 512])
    session = session.lower('s7_archived_cat_2', 'loop.parallelize', at=[2], integers=[18816, 512])
    session = session.lower('s7_archived_cat_3', 'loop.parallelize', at=[2], integers=[18816, 512])
    session = session.lower('s7_archived_cat_4', 'loop.parallelize', at=[2], integers=[18816, 512])
    session = session.lower('s7_archived_cat_5', 'loop.parallelize', at=[2], integers=[18816, 512])
    session = session.lower('s7_archived_cat_6', 'loop.parallelize', at=[2], integers=[18816, 512])
    session = session.lower('s7_archived_cat_7', 'loop.parallelize', at=[2], integers=[18816, 512])
    session = session.lower('s7_archived_cat_8', 'loop.parallelize', at=[2], integers=[18816, 512])
    session = session.lower('s7_archived_cat_9', 'loop.parallelize', at=[2], integers=[18816, 512])
    session = session.lower('s7_archived_cat_10', 'loop.parallelize', at=[2], integers=[20384, 512])
    session = session.lower('s7_archived_cat_11', 'loop.parallelize', at=[2], integers=[20384, 512])
    session = session.lower('s7_archived_cat_12', 'loop.parallelize', at=[2], integers=[20384, 512])
    session = session.lower('s7_archived_cat_13', 'loop.parallelize', at=[2], integers=[20384, 512])
    session = session.lower('s7_archived_cat_14', 'loop.parallelize', at=[2], integers=[20384, 512])
    session = session.lower('s7_archived_cat_15', 'loop.parallelize', at=[2], integers=[20384, 512])
    session = session.lower('s7_archived_cat_16', 'loop.parallelize', at=[2], integers=[20384, 512])
    session = session.lower('s7_archived_cat_17', 'loop.parallelize', at=[2], integers=[20384, 512])
    session = session.lower('s7_archived_cat_18', 'loop.parallelize', at=[2], integers=[20384, 512])
    session = session.lower('s7_archived_cat_19', 'loop.parallelize', at=[2], integers=[20384, 512])
    session = session.lower('s7_archived_cat_20', 'loop.parallelize', at=[2], integers=[4704, 512])
    session = session.lower('s7_archived_cat_21', 'loop.parallelize', at=[2], integers=[4704, 512])
    session = session.lower('s7_archived_cat_22', 'loop.parallelize', at=[2], integers=[4704, 512])
    session = session.lower('s7_archived_cat_23', 'loop.parallelize', at=[2], integers=[4704, 512])
    session = session.lower('s7_archived_cat_24', 'loop.parallelize', at=[2], integers=[4704, 512])
    session = session.lower('s7_archived_cat_25', 'loop.parallelize', at=[2], integers=[4704, 512])
    session = session.lower('s7_archived_cat_26', 'loop.parallelize', at=[2], integers=[4704, 512])
    session = session.lower('s7_archived_cat_27', 'loop.parallelize', at=[2], integers=[4704, 512])
    session = session.lower('s7_archived_cat_28', 'loop.parallelize', at=[2], integers=[4704, 512])
    session = session.lower('s7_archived_cat_29', 'loop.parallelize', at=[2], integers=[4704, 512])
    session = session.lower('s7_archived_cat_30', 'loop.parallelize', at=[2], integers=[6272, 512])
    session = session.lower('s7_archived_cat_31', 'loop.parallelize', at=[2], integers=[6272, 512])
    session = session.lower('s7_archived_cat_32', 'loop.parallelize', at=[2], integers=[6272, 512])
    session = session.lower('s7_archived_cat_33', 'loop.parallelize', at=[2], integers=[6272, 512])
    session = session.lower('s7_archived_cat_34', 'loop.parallelize', at=[2], integers=[6272, 512])
    session = session.lower('s7_archived_cat_35', 'loop.parallelize', at=[2], integers=[6272, 512])
    session = session.lower('s7_archived_cat_36', 'loop.parallelize', at=[2], integers=[6272, 512])
    session = session.lower('s7_archived_cat_37', 'loop.parallelize', at=[2], integers=[6272, 512])
    session = session.lower('s7_archived_cat_38', 'loop.parallelize', at=[2], integers=[6272, 512])
    session = session.lower('s7_archived_cat_39', 'loop.parallelize', at=[2], integers=[6272, 512])
    return session


def run(*, executable: Path | str | None = None, device: str = "kcert-materialize") -> Session:
    """Admit `source.mlir` + `contract.json` and apply the pass schedule."""
    contract = json.loads((HERE / "contract.json").read_text(encoding="utf-8"))
    kwargs = {"target": TARGET, "allowed_policies": ALLOWED_POLICIES, "device": device}
    if executable is not None:
        kwargs["executable"] = executable
    session = Session(HERE / "source.mlir", contract, **kwargs)
    return apply(session)


if __name__ == "__main__":
    print(run().mlir())
