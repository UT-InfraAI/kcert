"""KCert pass schedule for l3_model_18 (a100@v0, model_18_tf32_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_nchw_conv_0', 'contraction.tf32_mma', at=[], integers=[864], policy='a100-tf32-mma/v1')
    session = session.lower('s0_nchw_conv_1', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s2_archived_pool', 'floating.ordered_max', at=[16, 2, 0])
    session = session.lower('s2_archived_pool', 'loop.unroll_hint', at=[16, 2], integers=[2])
    session = session.lower('s2_archived_pool', 'loop.map_output_folds_tiled', at=[16], integers=[1728, 1024, 16], strings=['static_launch'])
    session = session.lower('s3_archived_conv_grouped_gemm_0', 'loop.parallelize', at=[3], integers=[384, 256])
    session = session.lower('s3_archived_conv_grouped_gemm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[16, 64, 8, 16, 64, 2, 1])
    session = session.lower('s3_archived_conv_grouped_gemm_2', 'loop.parallelize', at=[5], integers=[63504, 256])
    session = session.lower('s5_archived_conv_direct_0', 'contraction.ordered_fp32_conv', at=[], integers=[64, 128, 24, 16, 64, 2, 1])
    session = session.lower('s5_archived_conv_direct_1', 'loop.parallelize', at=[5], integers=[65535, 512])
    session = session.lower('s7_archived_conv_tf32_0', 'contraction.tf32_window_narrow', at=[], integers=[3456], policy='a100-tf32-mma/v1')
    session = session.lower('s7_archived_conv_tf32_1', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s9_archived_cat', 'loop.parallelize', at=[7], integers=[65535, 256])
    session = session.lower('s10_archived_conv_grouped_gemm_0', 'loop.parallelize', at=[3], integers=[512, 256])
    session = session.lower('s10_archived_conv_grouped_gemm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[16, 64, 8, 16, 64, 2, 1])
    session = session.lower('s10_archived_conv_grouped_gemm_2', 'loop.parallelize', at=[5], integers=[63504, 256])
    session = session.lower('s12_archived_conv_direct_0', 'contraction.ordered_fp32_conv', at=[], integers=[64, 128, 24, 16, 64, 2, 1])
    session = session.lower('s12_archived_conv_direct_1', 'loop.parallelize', at=[5], integers=[65535, 512])
    session = session.lower('s14_archived_conv_tf32_0', 'contraction.tf32_window_narrow', at=[], integers=[3456], policy='a100-tf32-mma/v1')
    session = session.lower('s14_archived_conv_tf32_1', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s16_archived_cat', 'loop.parallelize', at=[7], integers=[65535, 256])
    session = session.lower('s17_archived_conv_tf32_0', 'contraction.tf32_mma', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s17_archived_conv_tf32_1', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s19_archived_conv_1x1_tf32_0', 'contraction.tf32_mma_gemm', at=[], integers=[8000], policy='a100-tf32-mma/v1')
    session = session.lower('s19_archived_conv_1x1_tf32_1', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s21_archived_conv_tf32_0', 'contraction.tf32_window_narrow', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s21_archived_conv_tf32_1', 'loop.parallelize', at=[5], integers=[65535, 512])
    session = session.lower('s23_archived_cat', 'loop.parallelize', at=[7], integers=[65535, 256])
    session = session.lower('s24_archived_pool', 'floating.ordered_max', at=[20, 2, 0])
    session = session.lower('s24_archived_pool', 'loop.unroll_hint', at=[20, 2], integers=[2])
    session = session.lower('s24_archived_pool', 'loop.map_output_folds_tiled', at=[20], integers=[16384, 512, 2], strings=['static_launch'])
    session = session.lower('s25_archived_conv_tf32_0', 'contraction.tf32_mma', at=[], integers=[1728], policy='a100-tf32-mma/v1')
    session = session.lower('s25_archived_conv_tf32_1', 'loop.parallelize', at=[5], integers=[15876, 512])
    session = session.lower('s27_archived_conv_grouped_gemm_0', 'loop.parallelize', at=[3], integers=[1024, 256])
    session = session.lower('s27_archived_conv_grouped_gemm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s27_archived_conv_grouped_gemm_2', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s29_archived_conv_tf32_0', 'contraction.tf32_window_narrow', at=[], integers=[3456], policy='a100-tf32-mma/v1')
    session = session.lower('s29_archived_conv_tf32_1', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s31_archived_cat', 'loop.parallelize', at=[7], integers=[65535, 256])
    session = session.lower('s32_archived_conv_tf32_0', 'contraction.tf32_mma', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s32_archived_conv_tf32_1', 'loop.parallelize', at=[5], integers=[47628, 256])
    session = session.lower('s34_archived_conv_grouped_gemm_0', 'loop.parallelize', at=[3], integers=[2304, 256])
    session = session.lower('s34_archived_conv_grouped_gemm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s34_archived_conv_grouped_gemm_2', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s36_archived_conv_tf32_0', 'contraction.tf32_window_narrow', at=[], integers=[3456], policy='a100-tf32-mma/v1')
    session = session.lower('s36_archived_conv_tf32_1', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s38_archived_cat', 'loop.parallelize', at=[7], integers=[65535, 256])
    session = session.lower('s39_archived_conv_tf32_0', 'contraction.tf32_mma', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s39_archived_conv_tf32_1', 'loop.parallelize', at=[5], integers=[65535, 128])
    session = session.lower('s41_archived_conv_grouped_gemm_0', 'loop.parallelize', at=[3], integers=[2304, 256])
    session = session.lower('s41_archived_conv_grouped_gemm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s41_archived_conv_grouped_gemm_2', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s43_archived_conv_tf32_0', 'contraction.tf32_window_narrow', at=[], integers=[3456], policy='a100-tf32-mma/v1')
    session = session.lower('s43_archived_conv_tf32_1', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s45_archived_cat', 'loop.parallelize', at=[7], integers=[65535, 256])
    session = session.lower('s46_archived_conv_tf32_0', 'contraction.tf32_mma', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s46_archived_conv_tf32_1', 'loop.parallelize', at=[5], integers=[63504, 256])
    session = session.lower('s48_archived_conv_grouped_gemm_0', 'loop.parallelize', at=[3], integers=[4096, 256])
    session = session.lower('s48_archived_conv_grouped_gemm_1', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s48_archived_conv_grouped_gemm_2', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s50_nchw_conv_0', 'contraction.tf32_window_narrow', at=[], integers=[432], policy='a100-tf32-mma/v1')
    session = session.lower('s50_nchw_conv_1', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s52_archived_cat', 'loop.parallelize', at=[7], integers=[65535, 256])
    session = session.lower('s53_archived_pool', 'index.narrow_readonly', at=[16, 2, 0], integers=[32])
    session = session.lower('s53_archived_pool', 'floating.ordered_max', at=[16, 2, 0])
    session = session.lower('s53_archived_pool', 'loop.map_output_folds_tiled', at=[16], integers=[16384, 256, 2], strings=['static_launch'])
    session = session.lower('s54_archived_conv_tf32_0', 'contraction.tf32_mma', at=[], integers=[216], policy='a100-tf32-mma/v1')
    session = session.lower('s54_archived_conv_tf32_1', 'loop.parallelize', at=[5], integers=[7688, 512])
    session = session.lower('s56_nhwc_conv_0', 'loop.map_output_folds', at=[12], integers=[15376, 256])
    session = session.lower('s56_nhwc_conv_1', 'contraction.tf32_mma_gemm_epilogue', at=[], integers=[432], policy='a100-tf32-mma/v1')
    session = session.lower('s58_nchw_conv_0', 'contraction.tf32_window_narrow', at=[], integers=[432], policy='a100-tf32-mma/v1')
    session = session.lower('s58_nchw_conv_1', 'loop.parallelize', at=[5], integers=[61504, 256])
    session = session.lower('s60_archived_cat_0', 'loop.parallelize', at=[4], integers=[61504, 256])
    session = session.lower('s60_archived_cat_1', 'loop.parallelize', at=[7], integers=[65535, 256])
    session = session.lower('s61_archived_conv_gemm_0', 'loop.parallelize', at=[8], integers=[65535, 128])
    session = session.lower('s61_archived_conv_gemm_1', 'contraction.tf32_mma_gemm', at=[], integers=[7696], policy='a100-tf32-mma/v1')
    session = session.lower('s61_archived_conv_gemm_2', 'loop.parallelize', at=[5], integers=[65535, 128])
    session = session.lower('s63_archived_pool', 'loop.unroll_hint', at=[11, 2, 0], integers=[16])
    session = session.lower('s63_archived_pool', 'loop.unroll_hint', at=[11, 2], integers=[2])
    session = session.lower('s63_archived_pool', 'loop.map_output_folds_tiled', at=[11], integers=[8, 32, 32])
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
