"""KCert pass schedule for l3_model_12 (a100@v0, model_12_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_archived_conv_direct_0', 'loop.parallelize', at=[10], integers=[5986, 256])
    session = session.lower('s0_archived_conv_direct_1', 'contraction.ordered_fp32_conv', at=[], integers=[32, 32, 16, 32, 32, 4, 1])
    session = session.lower('s0_archived_conv_direct_2', 'loop.parallelize', at=[5], integers=[65535, 256])
    session = session.lower('s2_archived_conv_winograd_0', 'loop.parallelize', at=[6], integers=[144, 256])
    session = session.lower('s2_archived_conv_winograd_1', 'contraction.ordered_fp32_conv', at=[], integers=[2, 1, 864])
    session = session.lower('s2_archived_conv_winograd_2', 'contraction.ordered_fp32_conv', at=[], integers=[2, 1, 864])
    session = session.lower('s2_archived_conv_winograd_3', 'loop.parallelize', at=[8], integers=[65535, 256])
    session = session.lower('s4_archived_pool', 'floating.ordered_max', at=[16, 2, 0])
    session = session.lower('s4_archived_pool', 'loop.unroll_hint', at=[16, 2, 0], integers=[4])
    session = session.lower('s4_archived_pool', 'loop.map_output_folds_tiled', at=[16], integers=[640, 256, 8], strings=['static_launch'])
    session = session.lower('s5_archived_conv_winograd_0', 'loop.parallelize', at=[6], integers=[288, 256])
    session = session.lower('s5_archived_conv_winograd_1', 'contraction.ordered_fp32_conv', at=[], integers=[4, 1, 864])
    session = session.lower('s5_archived_conv_winograd_2', 'contraction.ordered_fp32_conv', at=[], integers=[4, 1, 864])
    session = session.lower('s5_archived_conv_winograd_3', 'contraction.ordered_fp32_conv', at=[], integers=[4, 1, 864])
    session = session.lower('s5_archived_conv_winograd_4', 'contraction.ordered_fp32_conv', at=[], integers=[4, 1, 864])
    session = session.lower('s5_archived_conv_winograd_5', 'loop.parallelize', at=[8], integers=[62720, 256])
    session = session.lower('s7_archived_conv_winograd_0', 'loop.parallelize', at=[6], integers=[576, 256])
    session = session.lower('s7_archived_conv_winograd_1', 'contraction.ordered_fp32_conv', at=[], integers=[4, 1, 864])
    session = session.lower('s7_archived_conv_winograd_2', 'contraction.ordered_fp32_conv', at=[], integers=[4, 1, 864])
    session = session.lower('s7_archived_conv_winograd_3', 'contraction.ordered_fp32_conv', at=[], integers=[4, 1, 864])
    session = session.lower('s7_archived_conv_winograd_4', 'contraction.ordered_fp32_conv', at=[], integers=[4, 1, 864])
    session = session.lower('s7_archived_conv_winograd_5', 'loop.parallelize', at=[8], integers=[62720, 256])
    session = session.lower('s9_archived_pool', 'index.narrow_readonly', at=[16, 2, 0], integers=[32])
    session = session.lower('s9_archived_pool', 'floating.ordered_max', at=[16, 2, 0])
    session = session.lower('s9_archived_pool', 'loop.unroll_hint', at=[16, 2, 0], integers=[4])
    session = session.lower('s9_archived_pool', 'loop.map_output_folds_tiled', at=[16], integers=[630, 256, 13], strings=['static_launch'])
    session = session.lower('s10_archived_conv_winograd_gemm_0', 'loop.parallelize', at=[14], integers=[2048, 256])
    session = session.lower('s10_archived_conv_winograd_gemm_1', 'loop.parallelize', at=[16], integers=[62720, 256])
    session = session.lower('s10_archived_conv_winograd_gemm_2', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s10_archived_conv_winograd_gemm_3', 'loop.parallelize', at=[23], integers=[31360, 256])
    session = session.lower('s12_archived_conv_winograd_gemm_0', 'loop.parallelize', at=[14], integers=[8192, 128])
    session = session.lower('s12_archived_conv_winograd_gemm_1', 'loop.parallelize', at=[16], integers=[65535, 128])
    session = session.lower('s12_archived_conv_winograd_gemm_2', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s12_archived_conv_winograd_gemm_3', 'loop.parallelize', at=[23], integers=[62720, 128])
    session = session.lower('s14_archived_conv_winograd_gemm_0', 'loop.parallelize', at=[14], integers=[8192, 128])
    session = session.lower('s14_archived_conv_winograd_gemm_1', 'loop.parallelize', at=[16], integers=[65535, 128])
    session = session.lower('s14_archived_conv_winograd_gemm_2', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s14_archived_conv_winograd_gemm_3', 'loop.parallelize', at=[23], integers=[62720, 128])
    session = session.lower('s16_archived_conv_winograd_gemm_0', 'loop.parallelize', at=[14], integers=[8192, 128])
    session = session.lower('s16_archived_conv_winograd_gemm_1', 'loop.parallelize', at=[16], integers=[65535, 128])
    session = session.lower('s16_archived_conv_winograd_gemm_2', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 128, 16, 32, 64, 4, 1])
    session = session.lower('s16_archived_conv_winograd_gemm_3', 'loop.parallelize', at=[23], integers=[62720, 128])
    session = session.lower('s18_archived_pool', 'loop.unroll_hint', at=[16, 2, 0], integers=[4])
    session = session.lower('s18_archived_pool', 'loop.map_output_folds_tiled', at=[16], integers=[2048, 256, 4], strings=['static_launch'])
    session = session.lower('s19_archived_conv_winograd_gemm_0', 'loop.parallelize', at=[14], integers=[16384, 128])
    session = session.lower('s19_archived_conv_winograd_gemm_1', 'loop.parallelize', at=[16], integers=[62720, 128])
    session = session.lower('s19_archived_conv_winograd_gemm_2', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s19_archived_conv_winograd_gemm_3', 'loop.parallelize', at=[23], integers=[31360, 128])
    session = session.lower('s21_archived_conv_winograd_gemm_0', 'loop.parallelize', at=[14], integers=[32768, 128])
    session = session.lower('s21_archived_conv_winograd_gemm_1', 'loop.parallelize', at=[16], integers=[65535, 128])
    session = session.lower('s21_archived_conv_winograd_gemm_2', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s21_archived_conv_winograd_gemm_3', 'loop.parallelize', at=[23], integers=[31360, 128])
    session = session.lower('s23_archived_conv_winograd_gemm_0', 'loop.parallelize', at=[14], integers=[32768, 128])
    session = session.lower('s23_archived_conv_winograd_gemm_1', 'loop.parallelize', at=[16], integers=[65535, 128])
    session = session.lower('s23_archived_conv_winograd_gemm_2', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s23_archived_conv_winograd_gemm_3', 'loop.parallelize', at=[23], integers=[31360, 128])
    session = session.lower('s25_archived_conv_winograd_gemm_0', 'loop.parallelize', at=[14], integers=[32768, 128])
    session = session.lower('s25_archived_conv_winograd_gemm_1', 'loop.parallelize', at=[16], integers=[65535, 128])
    session = session.lower('s25_archived_conv_winograd_gemm_2', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s25_archived_conv_winograd_gemm_3', 'loop.parallelize', at=[23], integers=[31360, 128])
    session = session.lower('s27_archived_pool', 'index.narrow_readonly', at=[16, 2, 0], integers=[32])
    session = session.lower('s27_archived_pool', 'loop.unroll_hint', at=[16, 2, 0], integers=[4])
    session = session.lower('s27_archived_pool', 'loop.unroll_hint', at=[16, 2], integers=[2])
    session = session.lower('s27_archived_pool', 'loop.map_output_folds_tiled', at=[16], integers=[5120, 256, 1], strings=['static_launch'])
    session = session.lower('s28_archived_conv_winograd_gemm_0', 'loop.parallelize', at=[14], integers=[16384, 256])
    session = session.lower('s28_archived_conv_winograd_gemm_1', 'loop.parallelize', at=[16], integers=[15680, 256])
    session = session.lower('s28_archived_conv_winograd_gemm_2', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s28_archived_conv_winograd_gemm_3', 'loop.parallelize', at=[23], integers=[3920, 256])
    session = session.lower('s30_archived_conv_winograd_gemm_0', 'loop.parallelize', at=[14], integers=[16384, 256])
    session = session.lower('s30_archived_conv_winograd_gemm_1', 'loop.parallelize', at=[16], integers=[15680, 256])
    session = session.lower('s30_archived_conv_winograd_gemm_2', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s30_archived_conv_winograd_gemm_3', 'loop.parallelize', at=[23], integers=[3920, 256])
    session = session.lower('s32_archived_conv_winograd_gemm_0', 'loop.parallelize', at=[14], integers=[16384, 256])
    session = session.lower('s32_archived_conv_winograd_gemm_1', 'loop.parallelize', at=[16], integers=[15680, 256])
    session = session.lower('s32_archived_conv_winograd_gemm_2', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s32_archived_conv_winograd_gemm_3', 'loop.parallelize', at=[23], integers=[3920, 256])
    session = session.lower('s34_archived_conv_winograd_gemm_0', 'loop.parallelize', at=[14], integers=[16384, 256])
    session = session.lower('s34_archived_conv_winograd_gemm_1', 'loop.parallelize', at=[16], integers=[15680, 256])
    session = session.lower('s34_archived_conv_winograd_gemm_2', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 1])
    session = session.lower('s34_archived_conv_winograd_gemm_3', 'loop.parallelize', at=[23], integers=[3920, 256])
    session = session.lower('s36_archived_pool', 'index.narrow_readonly', at=[16, 2, 0], integers=[32])
    session = session.lower('s36_archived_pool', 'floating.ordered_max', at=[16, 2, 0])
    session = session.lower('s36_archived_pool', 'loop.unroll_hint', at=[16, 2, 0], integers=[4])
    session = session.lower('s36_archived_pool', 'loop.map_output_folds_tiled', at=[16], integers=[10, 256, 64], strings=['static_launch'])
    session = session.lower('s37_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[128, 8, 8, 128, 8, 32, 1])
    session = session.lower('s37_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[10, 256, 16], strings=['static_launch'])
    session = session.lower('s39_archived_gemm_splitk_t_0', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 8, 16, 64, 8, 16, 1])
    session = session.lower('s39_archived_gemm_splitk_t_1', 'loop.map_output_folds_tiled', at=[8], integers=[10, 256, 16], strings=['static_launch'])
    session = session.lower('s41_archived_gemm_tiles', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[8, 64, 8, 8, 64, 2, 1])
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
