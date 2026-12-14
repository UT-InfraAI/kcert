"""KCert pass schedule for l3_model_21 (a100@v0, model_21_tf32_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_archived_conv_1x1_tf32_0', 'contraction.tf32_mma_gemm', at=[], integers=[864], policy='a100-tf32-mma/v1')
    session = session.lower('s0_archived_conv_1x1_tf32_1', 'contraction.tf32_mma_gemm', at=[], integers=[864], policy='a100-tf32-mma/v1')
    session = session.lower('s0_archived_conv_1x1_tf32_2', 'contraction.tf32_mma_gemm', at=[], integers=[864], policy='a100-tf32-mma/v1')
    session = session.lower('s0_archived_conv_1x1_tf32_3', 'contraction.tf32_mma_gemm', at=[], integers=[864], policy='a100-tf32-mma/v1')
    session = session.lower('s0_archived_conv_1x1_tf32_4', 'contraction.tf32_mma_gemm', at=[], integers=[864], policy='a100-tf32-mma/v1')
    session = session.lower('s0_archived_conv_1x1_tf32_5', 'contraction.tf32_mma_gemm', at=[], integers=[864], policy='a100-tf32-mma/v1')
    session = session.lower('s0_archived_conv_1x1_tf32_6', 'contraction.tf32_mma_gemm', at=[], integers=[864], policy='a100-tf32-mma/v1')
    session = session.lower('s0_archived_conv_1x1_tf32_7', 'contraction.tf32_mma_gemm', at=[], integers=[864], policy='a100-tf32-mma/v1')
    session = session.lower('s0_archived_conv_1x1_tf32_8', 'contraction.tf32_mma_gemm', at=[], integers=[864], policy='a100-tf32-mma/v1')
    session = session.lower('s0_archived_conv_1x1_tf32_9', 'contraction.tf32_mma_gemm', at=[], integers=[864], policy='a100-tf32-mma/v1')
    session = session.lower('s1_archived_elementwise', 'loop.parallelize', at=[5], integers=[864, 1024])
    session = session.lower('s2_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s2_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[672, 128, 2], strings=['static_launch'])
    session = session.lower('s2_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s2_archived_bn_stats_1', 'loop.unroll_hint', at=[11, 1, 2], integers=[8])
    session = session.lower('s2_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[672, 32])
    session = session.lower('s2_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[3, 256])
    session = session.lower('s3_archived_bn_apply', 'loop.parallelize', at=[6], integers=[65535, 1024])
    session = session.lower('s3_archived_bn_apply', 'loop.vectorize', at=[13], integers=[4])
    session = session.lower('s5_archived_conv_folds', 'loop.unroll_hint', at=[15, 8, 2], integers=[25])
    session = session.lower('s5_archived_conv_folds', 'loop.map_output_folds_tiled', at=[15], integers=[6720, 128, 1], strings=['static_launch'])
    session = session.lower('s6_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s6_archived_bn_stats_0', 'loop.unroll_hint', at=[8, 2, 2], integers=[8])
    session = session.lower('s6_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[672, 256, 1], strings=['static_launch'])
    session = session.lower('s6_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s6_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[672, 32])
    session = session.lower('s6_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[3, 256])
    session = session.lower('s7_archived_bn_apply', 'loop.parallelize', at=[6], integers=[41160, 512])
    session = session.lower('s7_archived_bn_apply', 'loop.vectorize', at=[13], integers=[4])
    session = session.lower('s9_archived_conv_1x1_tf32', 'contraction.tf32_mma_gemm', at=[], integers=[432], policy='a100-tf32-mma/v1')
    session = session.lower('s10_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s10_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[192, 32, 8], strings=['static_launch'])
    session = session.lower('s10_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s10_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[192, 32])
    session = session.lower('s10_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[1, 192])
    session = session.lower('s11_archived_bn_apply', 'loop.parallelize', at=[4], integers=[3456, 1024])
    session = session.lower('s11_archived_bn_apply', 'loop.vectorize', at=[11], integers=[4])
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
