"""KCert pass schedule for l3_model_08 (h100@v0, model_08_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_archived_conv_direct_0', 'loop.parallelize', at=[10], integers=[2993, 512])
    session = session.lower('s0_archived_conv_direct_1', 'contraction.ordered_fp32_conv', at=[], integers=[32, 32, 16, 32, 32, 4, 1])
    session = session.lower('s1_archived_elementwise', 'loop.parallelize', at=[5], integers=[1, 1024])
    session = session.lower('s2_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s2_archived_bn_stats_0', 'loop.unroll_hint', at=[8, 2, 2], integers=[16])
    session = session.lower('s2_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[64, 32, 32], strings=['static_launch'])
    session = session.lower('s2_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s2_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[64, 32])
    session = session.lower('s2_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 64])
    session = session.lower('s3_archived_bn_apply', 'loop.parallelize', at=[5], integers=[62720, 128])
    session = session.lower('s3_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s5_archived_conv_winograd_0', 'loop.parallelize', at=[6], integers=[288, 128])
    session = session.lower('s5_archived_conv_winograd_1', 'contraction.ordered_fp32_conv', at=[], integers=[2, 1, 1728])
    session = session.lower('s5_archived_conv_winograd_2', 'contraction.ordered_fp32_conv', at=[], integers=[2, 1, 1728])
    session = session.lower('s5_archived_conv_winograd_3', 'loop.parallelize', at=[7], integers=[65535, 128])
    session = session.lower('s6_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s6_archived_bn_stats_0', 'loop.unroll_hint', at=[8, 2, 2], integers=[16])
    session = session.lower('s6_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[64, 32, 32], strings=['static_launch'])
    session = session.lower('s6_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s6_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[64, 32])
    session = session.lower('s6_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 64])
    session = session.lower('s7_archived_bn_apply', 'loop.parallelize', at=[4], integers=[31360, 256])
    session = session.lower('s7_archived_bn_apply', 'loop.vectorize', at=[11], integers=[4])
    session = session.lower('s8_archived_conv_direct', 'contraction.ordered_fp32_conv', at=[], integers=[16, 64, 8, 16, 64, 2, 1])
    session = session.lower('s9_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s9_archived_bn_stats_0', 'loop.unroll_hint', at=[8, 2, 2], integers=[16])
    session = session.lower('s9_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[64, 32, 32], strings=['static_launch'])
    session = session.lower('s9_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s9_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[64, 32])
    session = session.lower('s9_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 64])
    session = session.lower('s10_archived_bn_apply', 'loop.parallelize', at=[4], integers=[31360, 256])
    session = session.lower('s10_archived_bn_apply', 'loop.vectorize', at=[11], integers=[4])
    session = session.lower('s11_archived_elementwise', 'loop.parallelize', at=[3], integers=[65535, 256])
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
