"""KCert pass schedule for l3_model_25 (h100@v0, model_25_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_archived_conv_grouped_gemm_0', 'loop.parallelize', at=[3], integers=[375, 256])
    session = session.lower('s0_archived_conv_grouped_gemm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[8, 64, 8, 8, 64, 2, 1])
    session = session.lower('s1_archived_elementwise', 'loop.parallelize', at=[6], integers=[216, 128])
    session = session.lower('s2_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s2_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[120, 32, 16], strings=['static_launch'])
    session = session.lower('s2_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s2_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[120, 32])
    session = session.lower('s2_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 128])
    session = session.lower('s3_archived_bn_apply', 'loop.parallelize', at=[5], integers=[29400, 512])
    session = session.lower('s3_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s5_archived_conv_folds', 'loop.map_output_folds', at=[12], integers=[864, 256])
    session = session.lower('s6_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s6_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[120, 32, 16], strings=['static_launch'])
    session = session.lower('s6_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s6_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[120, 32])
    session = session.lower('s6_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 128])
    session = session.lower('s7_archived_bn_apply', 'loop.parallelize', at=[4], integers=[58800, 256])
    session = session.lower('s7_archived_bn_apply', 'loop.vectorize', at=[11], integers=[4])
    session = session.lower('s8_archived_elementwise', 'loop.parallelize', at=[11], integers=[65535, 256])
    session = session.lower('s9_archived_conv_grouped_gemm_0', 'loop.parallelize', at=[3], integers=[750, 256])
    session = session.lower('s9_archived_conv_grouped_gemm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[16, 64, 8, 16, 64, 2, 1])
    session = session.lower('s10_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s10_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[480, 64, 4], strings=['static_launch'])
    session = session.lower('s10_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s10_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[480, 32])
    session = session.lower('s10_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[2, 256])
    session = session.lower('s11_archived_bn_apply', 'loop.parallelize', at=[5], integers=[65535, 512])
    session = session.lower('s11_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s13_archived_conv_grouped_gemm_0', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s13_archived_conv_grouped_gemm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s13_archived_conv_grouped_gemm_2', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s13_archived_conv_grouped_gemm_3', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s13_archived_conv_grouped_gemm_4', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s13_archived_conv_grouped_gemm_5', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s13_archived_conv_grouped_gemm_6', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s13_archived_conv_grouped_gemm_7', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s13_archived_conv_grouped_gemm_8', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s13_archived_conv_grouped_gemm_9', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s14_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s14_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[480, 64, 4], strings=['static_launch'])
    session = session.lower('s14_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s14_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[480, 32])
    session = session.lower('s14_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[2, 256])
    session = session.lower('s15_archived_bn_apply', 'loop.parallelize', at=[4], integers=[58800, 1024])
    session = session.lower('s15_archived_bn_apply', 'loop.vectorize', at=[11], integers=[4])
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
