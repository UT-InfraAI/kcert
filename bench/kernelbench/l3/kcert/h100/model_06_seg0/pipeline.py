"""KCert pass schedule for l3_model_06 (h100@v0, model_06_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_archived_conv_grouped_gemm_0', 'loop.parallelize', at=[3], integers=[3600, 256])
    session = session.lower('s0_archived_conv_grouped_gemm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s0_archived_conv_grouped_gemm_2', 'loop.parallelize', at=[4], integers=[65535, 256])
    session = session.lower('s1_archived_conv_grouped_gemm_0', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s1_archived_conv_grouped_gemm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s1_archived_conv_grouped_gemm_2', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s1_archived_conv_grouped_gemm_3', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s1_archived_conv_grouped_gemm_4', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s1_archived_conv_grouped_gemm_5', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s1_archived_conv_grouped_gemm_6', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s1_archived_conv_grouped_gemm_7', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s1_archived_conv_grouped_gemm_8', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s1_archived_conv_grouped_gemm_9', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s1_archived_conv_grouped_gemm_10', 'loop.parallelize', at=[4], integers=[65535, 128])
    session = session.lower('s2_archived_conv_winograd_0', 'loop.parallelize', at=[8], integers=[1512, 128])
    session = session.lower('s2_archived_conv_winograd_1', 'contraction.ordered_fp32_conv', at=[], integers=[2, 1, 1728])
    session = session.lower('s2_archived_conv_winograd_2', 'contraction.ordered_fp32_conv', at=[], integers=[2, 1, 1728])
    session = session.lower('s2_archived_conv_winograd_3', 'contraction.ordered_fp32_conv', at=[], integers=[2, 1, 1728])
    session = session.lower('s2_archived_conv_winograd_4', 'contraction.ordered_fp32_conv', at=[], integers=[2, 1, 1728])
    session = session.lower('s2_archived_conv_winograd_5', 'contraction.ordered_fp32_conv', at=[], integers=[2, 1, 1728])
    session = session.lower('s2_archived_conv_winograd_6', 'contraction.ordered_fp32_conv', at=[], integers=[2, 1, 1728])
    session = session.lower('s2_archived_conv_winograd_7', 'contraction.ordered_fp32_conv', at=[], integers=[2, 1, 1728])
    session = session.lower('s2_archived_conv_winograd_8', 'loop.parallelize', at=[7], integers=[65535, 128])
    session = session.lower('s3_archived_conv_grouped_gemm_0', 'loop.parallelize', at=[3], integers=[300, 256])
    session = session.lower('s3_archived_conv_grouped_gemm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[16, 64, 8, 16, 64, 2, 1])
    session = session.lower('s3_archived_conv_grouped_gemm_2', 'loop.parallelize', at=[4], integers=[31360, 256])
    session = session.lower('s4_archived_conv_direct_0', 'loop.parallelize', at=[10], integers=[32490, 256])
    session = session.lower('s4_archived_conv_direct_1', 'contraction.ordered_fp32_conv', at=[], integers=[16, 128, 8, 16, 64, 2, 1])
    session = session.lower('s4_archived_conv_direct_2', 'loop.parallelize', at=[4], integers=[65535, 256])
    session = session.lower('s5_archived_pool', 'index.narrow_readonly', at=[20, 2, 0], integers=[32])
    session = session.lower('s5_archived_pool', 'floating.ordered_max', at=[20, 2, 0])
    session = session.lower('s5_archived_pool', 'loop.unroll_hint', at=[20, 2], integers=[2])
    session = session.lower('s5_archived_pool', 'loop.map_output_folds_tiled', at=[20], integers=[128, 512, 49], strings=['static_launch'])
    session = session.lower('s6_archived_conv_grouped_gemm_0', 'loop.parallelize', at=[3], integers=[2400, 128])
    session = session.lower('s6_archived_conv_grouped_gemm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s6_archived_conv_grouped_gemm_2', 'loop.parallelize', at=[4], integers=[65535, 128])
    session = session.lower('s7_archived_cat', 'loop.parallelize', at=[17], integers=[65535, 256])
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
