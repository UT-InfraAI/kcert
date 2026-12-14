"""KCert pass schedule for l3_model_25 (h100@v0, model_25_wgmma_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_archived_conv_grouped_gemm_0', 'loop.parallelize', at=[3], integers=[750, 128])
    session = session.lower('s0_archived_conv_grouped_gemm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[8, 64, 8, 8, 64, 2, 1])
    session = session.lower('s1_archived_elementwise', 'loop.parallelize', at=[6], integers=[216, 1024])
    session = session.lower('s2_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s2_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[120, 32, 16], strings=['static_launch'])
    session = session.lower('s2_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s2_archived_bn_stats_1', 'loop.unroll_hint', at=[11, 1, 2], integers=[16])
    session = session.lower('s2_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[120, 32])
    session = session.lower('s3_archived_bn_apply', 'loop.parallelize', at=[5], integers=[65535, 128])
    session = session.lower('s3_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s5_archived_conv_folds', 'index.narrow_readonly', at=[12, 8, 2], integers=[32])
    session = session.lower('s5_archived_conv_folds', 'loop.unroll_hint', at=[12, 8, 2], integers=[9])
    session = session.lower('s5_archived_conv_folds', 'loop.map_output_folds_tiled', at=[12], integers=[1200, 256, 2], strings=['static_launch'])
    session = session.lower('s6_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s6_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[120, 32, 16], strings=['static_launch'])
    session = session.lower('s6_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s6_archived_bn_stats_1', 'loop.unroll_hint', at=[11, 1, 2], integers=[16])
    session = session.lower('s6_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[120, 32])
    session = session.lower('s7_archived_bn_apply', 'loop.parallelize', at=[4], integers=[58800, 256])
    session = session.lower('s7_archived_bn_apply', 'loop.vectorize', at=[11], integers=[4])
    session = session.lower('s8_archived_elementwise', 'loop.parallelize', at=[11], integers=[65535, 256])
    session = session.lower('s9_archived_conv_grouped_tf32_0', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_1', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_2', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_3', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_4', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_5', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_6', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_7', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_8', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_9', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_10', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_11', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_12', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_13', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_14', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_15', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_16', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_17', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_18', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_19', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_20', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_21', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_22', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_23', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_24', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_25', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_26', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_27', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_28', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s9_archived_conv_grouped_tf32_29', 'contraction.tf32_mma_gemm', at=[], integers=[784], policy='a100-tf32-mma/v1')
    session = session.lower('s10_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s10_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[480, 256, 1], strings=['static_launch'])
    session = session.lower('s10_archived_bn_stats_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s10_archived_bn_stats_1', 'loop.map_output_folds', at=[11], integers=[480, 32])
    session = session.lower('s10_archived_bn_stats_2', 'loop.parallelize', at=[9], integers=[2, 256])
    session = session.lower('s11_archived_bn_apply', 'loop.parallelize', at=[5], integers=[65535, 512])
    session = session.lower('s11_archived_bn_apply', 'loop.vectorize', at=[12], integers=[4])
    session = session.lower('s13_archived_conv_1x1_tf32', 'contraction.tf32_mma_gemm', at=[], integers=[15680], policy='a100-tf32-mma/v1')
    session = session.lower('s14_archived_bn_stats_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s14_archived_bn_stats_0', 'loop.map_output_folds_tiled', at=[8], integers=[480, 256, 1], strings=['static_launch'])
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
