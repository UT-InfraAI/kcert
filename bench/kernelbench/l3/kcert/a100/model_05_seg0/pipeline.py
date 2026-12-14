"""KCert pass schedule for l3_model_05 (a100@v0, model_05_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_archived_conv_s2d_0', 'loop.parallelize', at=[10], integers=[65535, 256])
    session = session.lower('s0_archived_conv_s2d_1', 'loop.parallelize', at=[7], integers=[162, 256])
    session = session.lower('s0_archived_conv_s2d_2', 'contraction.ordered_fp32_conv', at=[], integers=[96, 64, 8, 48, 32, 4, 1])
    session = session.lower('s0_archived_conv_s2d_3', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s2_archived_pool', 'index.narrow_readonly', at=[16, 2, 0], integers=[32])
    session = session.lower('s2_archived_pool', 'floating.ordered_max', at=[16, 2, 0])
    session = session.lower('s2_archived_pool', 'loop.map_output_folds', at=[16], integers=[65535, 512])
    session = session.lower('s3_archived_conv_fft_0', 'loop.parallelize', at=[50], integers=[1, 64])
    session = session.lower('s3_archived_conv_fft_1', 'loop.parallelize', at=[7], integers=[4, 256])
    session = session.lower('s3_archived_conv_fft_2', 'loop.parallelize', at=[7], integers=[14, 256])
    session = session.lower('s3_archived_conv_fft_3', 'loop.parallelize', at=[7], integers=[272, 256])
    session = session.lower('s3_archived_conv_fft_4', 'loop.parallelize', at=[10], integers=[5, 256])
    session = session.lower('s3_archived_conv_fft_5', 'loop.parallelize', at=[8], integers=[5, 256])
    session = session.lower('s3_archived_conv_fft_6', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 32, 16, 32, 32, 4, 1])
    session = session.lower('s3_archived_conv_fft_7', 'contraction.ordered_fp32_tiles', at=[], integers=[16, 64, 8, 16, 64, 2, 1])
    session = session.lower('s3_archived_conv_fft_8', 'loop.parallelize', at=[9], integers=[65535, 512])
    session = session.lower('s3_archived_conv_fft_9', 'loop.parallelize', at=[12], integers=[24576, 512])
    session = session.lower('s3_archived_conv_fft_10', 'loop.map_output_folds', at=[10], integers=[16384, 128])
    session = session.lower('s3_archived_conv_fft_11', 'loop.map_output_folds', at=[12], integers=[16384, 128])
    session = session.lower('s3_archived_conv_fft_12', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s3_archived_conv_fft_13', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s3_archived_conv_fft_14', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 32, 16, 32, 32, 4, 1])
    session = session.lower('s3_archived_conv_fft_15', 'loop.parallelize', at=[7], integers=[65535, 512])
    session = session.lower('s5_archived_pool', 'index.narrow_readonly', at=[16, 2, 0], integers=[32])
    session = session.lower('s5_archived_pool', 'loop.unroll_hint', at=[16, 2], integers=[2])
    session = session.lower('s5_archived_pool', 'loop.map_output_folds_tiled', at=[16], integers=[65535, 256, 1], strings=['static_launch'])
    session = session.lower('s6_archived_conv_winograd_gemm_0', 'loop.parallelize', at=[12], integers=[192, 512])
    session = session.lower('s6_archived_conv_winograd_gemm_1', 'loop.parallelize', at=[13], integers=[25088, 512])
    session = session.lower('s6_archived_conv_winograd_gemm_2', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s6_archived_conv_winograd_gemm_3', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s6_archived_conv_winograd_gemm_4', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s6_archived_conv_winograd_gemm_5', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s6_archived_conv_winograd_gemm_6', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s6_archived_conv_winograd_gemm_7', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s6_archived_conv_winograd_gemm_8', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s6_archived_conv_winograd_gemm_9', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s6_archived_conv_winograd_gemm_10', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s6_archived_conv_winograd_gemm_11', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s6_archived_conv_winograd_gemm_12', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s6_archived_conv_winograd_gemm_13', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s6_archived_conv_winograd_gemm_14', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s6_archived_conv_winograd_gemm_15', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s6_archived_conv_winograd_gemm_16', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s6_archived_conv_winograd_gemm_17', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s6_archived_conv_winograd_gemm_18', 'loop.parallelize', at=[8], integers=[65535, 512])
    session = session.lower('s8_archived_conv_winograd_gemm_0', 'loop.parallelize', at=[12], integers=[576, 256])
    session = session.lower('s8_archived_conv_winograd_gemm_1', 'loop.parallelize', at=[13], integers=[65535, 256])
    session = session.lower('s8_archived_conv_winograd_gemm_2', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s8_archived_conv_winograd_gemm_3', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s8_archived_conv_winograd_gemm_4', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s8_archived_conv_winograd_gemm_5', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s8_archived_conv_winograd_gemm_6', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s8_archived_conv_winograd_gemm_7', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s8_archived_conv_winograd_gemm_8', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s8_archived_conv_winograd_gemm_9', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s8_archived_conv_winograd_gemm_10', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s8_archived_conv_winograd_gemm_11', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s8_archived_conv_winograd_gemm_12', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s8_archived_conv_winograd_gemm_13', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s8_archived_conv_winograd_gemm_14', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s8_archived_conv_winograd_gemm_15', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s8_archived_conv_winograd_gemm_16', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s8_archived_conv_winograd_gemm_17', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s8_archived_conv_winograd_gemm_18', 'loop.parallelize', at=[8], integers=[65535, 256])
    session = session.lower('s10_archived_conv_winograd_gemm_0', 'loop.parallelize', at=[12], integers=[384, 256])
    session = session.lower('s10_archived_conv_winograd_gemm_1', 'loop.parallelize', at=[13], integers=[65535, 256])
    session = session.lower('s10_archived_conv_winograd_gemm_2', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s10_archived_conv_winograd_gemm_3', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s10_archived_conv_winograd_gemm_4', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s10_archived_conv_winograd_gemm_5', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s10_archived_conv_winograd_gemm_6', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s10_archived_conv_winograd_gemm_7', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s10_archived_conv_winograd_gemm_8', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s10_archived_conv_winograd_gemm_9', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s10_archived_conv_winograd_gemm_10', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s10_archived_conv_winograd_gemm_11', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s10_archived_conv_winograd_gemm_12', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s10_archived_conv_winograd_gemm_13', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s10_archived_conv_winograd_gemm_14', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s10_archived_conv_winograd_gemm_15', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s10_archived_conv_winograd_gemm_16', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s10_archived_conv_winograd_gemm_17', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s10_archived_conv_winograd_gemm_18', 'loop.parallelize', at=[8], integers=[65535, 256])
    session = session.lower('s12_archived_pool', 'index.narrow_readonly', at=[16, 2, 0], integers=[32])
    session = session.lower('s12_archived_pool', 'floating.ordered_max', at=[16, 2, 0])
    session = session.lower('s12_archived_pool', 'loop.unroll_hint', at=[16, 2], integers=[2])
    session = session.lower('s12_archived_pool', 'loop.map_output_folds_tiled', at=[16], integers=[227, 256, 36], strings=['static_launch'])
    session = session.lower('s13_archived_gemm_splitk_0', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s13_archived_gemm_splitk_1', 'index.narrow_readonly', at=[7, 1, 0], integers=[32])
    session = session.lower('s13_archived_gemm_splitk_1', 'loop.unroll_hint', at=[7, 1, 0], integers=[2])
    session = session.lower('s13_archived_gemm_splitk_1', 'loop.map_output_folds', at=[7], integers=[16384, 256])
    session = session.lower('s15_archived_gemm_splitk_0', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s15_archived_gemm_splitk_1', 'index.narrow_readonly', at=[7, 1, 0], integers=[32])
    session = session.lower('s15_archived_gemm_splitk_1', 'loop.unroll_hint', at=[7, 1, 0], integers=[2])
    session = session.lower('s15_archived_gemm_splitk_1', 'loop.map_output_folds', at=[7], integers=[8192, 512])
    session = session.lower('s17_archived_gemm_splitk_0', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s17_archived_gemm_splitk_1', 'index.narrow_readonly', at=[7, 1, 0], integers=[32])
    session = session.lower('s17_archived_gemm_splitk_1', 'loop.unroll_hint', at=[7, 1, 0], integers=[2])
    session = session.lower('s17_archived_gemm_splitk_1', 'loop.map_output_folds', at=[7], integers=[2000, 512])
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
